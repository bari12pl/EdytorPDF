#ifndef Wersja
  #define Wersja "1.0"
#endif

[Setup]
AppId={{9A9E3A75-FB1F-4F02-8FF9-B38B4DD1CAFC}
AppName=Edytor PDF
AppVersion={#Wersja}
AppVerName=Edytor PDF {#Wersja}
DefaultDirName={autopf}\Edytor PDF
DefaultGroupName=Edytor PDF
DisableProgramGroupPage=yes
PrivilegesRequired=lowest
PrivilegesRequiredOverridesAllowed=dialog
OutputDir=Output
OutputBaseFilename=Edytor_PDF_Instalator
SetupIconFile=ikona.ico
UninstallDisplayIcon={app}\Edytor_PDF.exe
UninstallDisplayName=Edytor PDF
Compression=lzma2/max
SolidCompression=yes
WizardStyle=modern
ArchitecturesAllowed=x64compatible
ArchitecturesInstallIn64BitMode=x64compatible
CloseApplications=yes
ChangesAssociations=yes

[Languages]
Name: "polish"; MessagesFile: "compiler:Languages\Polish.isl"

[Tasks]
Name: "desktopicon"; Description: "{cm:CreateDesktopIcon}"; GroupDescription: "{cm:AdditionalIcons}"

[InstallDelete]
Type: filesandordirs; Name: "{app}\_internal"

[Files]
Source: "dist\Edytor_PDF\*"; DestDir: "{app}"; Flags: ignoreversion recursesubdirs createallsubdirs

[Icons]
Name: "{autoprograms}\Edytor PDF"; Filename: "{app}\Edytor_PDF.exe"
Name: "{autodesktop}\Edytor PDF"; Filename: "{app}\Edytor_PDF.exe"; Tasks: desktopicon

[Registry]
; "Otwórz za pomocą" przy plikach PDF (nie zmienia programu domyślnego)
Root: HKA; Subkey: "Software\Classes\.pdf\OpenWithProgids"; ValueType: string; ValueName: "EdytorPDF.Dokument"; ValueData: ""; Flags: uninsdeletevalue
Root: HKA; Subkey: "Software\Classes\EdytorPDF.Dokument"; ValueType: string; ValueName: ""; ValueData: "Dokument PDF"; Flags: uninsdeletekey
Root: HKA; Subkey: "Software\Classes\EdytorPDF.Dokument\shell\open\command"; ValueType: string; ValueName: ""; ValueData: """{app}\Edytor_PDF.exe"" ""%1"""
Root: HKA; Subkey: "Software\Classes\.epdf"; ValueType: string; ValueName: ""; ValueData: "EdytorPDF.Roboczy"; Flags: uninsdeletevalue
Root: HKA; Subkey: "Software\Classes\EdytorPDF.Roboczy"; ValueType: string; ValueName: ""; ValueData: "Wersja robocza Edytora PDF"; Flags: uninsdeletekey
Root: HKA; Subkey: "Software\Classes\EdytorPDF.Roboczy\DefaultIcon"; ValueType: string; ValueName: ""; ValueData: "{app}\Edytor_PDF.exe,0"
Root: HKA; Subkey: "Software\Classes\EdytorPDF.Roboczy\shell\open\command"; ValueType: string; ValueName: ""; ValueData: """{app}\Edytor_PDF.exe"" ""%1"""

[Run]
Filename: "{app}\Edytor_PDF.exe"; Description: "Uruchom Edytor PDF"; Flags: nowait postinstall skipifsilent
Filename: "{app}\Edytor_PDF.exe"; Flags: nowait; Check: WizardSilent
