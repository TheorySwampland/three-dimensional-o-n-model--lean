module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Split.Setup
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive.Lapse
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive.Volume
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Swap
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Marks.Price
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Occupation.Free
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Integral

/-! Select the unique path reaching the specified negative leg v. The
other path is read on the remaining graph. Its two possible endpoints
are counted by label, even for coincident positive sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Mark

open NonGaussian NonGaussian.Bridge Scaling.Collision MeasureTheory
open StatisticalMechanics.PhaseDiagram.XY (evaluation)
open Bridge.Occupation (unit double)
open scoped ENNReal

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (g : Bridge.Graph I E)

def single (x t u v : I) : Measure (History I) :=
  (Marked.law g 1 v x).withDensity (fun s => ENNReal.ofReal (response g (s 0) u t))

def paired (x t u v : I) := single g x t u v + single g t x u v

def rest (x v y z w : I) (q : I → ℝ) : ℝ :=
  Sector.residual g q (double y + double w) (double z + unit x + unit v)

def price (x v : I) (f : Fin 3 → I) (q : I → ℝ) : ℝ :=
  ∑ σ : Equiv.Perm (Fin 3), rest g x v (f (σ 0)) (f (σ 1)) (f (σ 2)) q

omit [Fintype I] [Fintype E] [DecidableEq I] in
def dipole (x t u v y : I) :=
  evaluation x * evaluation t * evaluation v / (evaluation y ^ 2 * evaluation u)

omit [Fintype I] [Fintype E] [DecidableEq I] in
def triple (x t u v y z w : I) :=
  evaluation x * evaluation t * evaluation v * evaluation z ^ 2 /
    (evaluation y ^ 2 * evaluation w ^ 2 * evaluation u)

def excess (ν : State) (x t u v y : Site) :=
  (Dipole.corr ν (dipole x t u v y) - twoPoint ν (v-u) * Split.U ν x t y y) / 2

def Charges (ρ : Fusion.Slope) (ν : State) (x t u v : Site) (Y : Finset Site)
    (r : ℕ) (L : ℝ) : Prop :=
  ∀ l : ℕ, 1 ≤ l → l ≤ r →
    ∀ y ∈ Y, ∀ z ∈ Y, ∀ w ∈ Y, (l : ℝ) ≤ dist y z → (l : ℝ) ≤ dist y w →
    (l : ℝ) ≤ dist z w → Dipole.corr ν (triple x t u v y z w) ≤ L * ((l:ℝ)^(-ρ.val))^3

def Exposure (ρ : Fusion.Slope) (ν : State) : Prop :=
  ∀ (x t u v : Site) (Y : Finset Site) (r : ℕ) (L : ℝ), 0 ≤ L →
    Charges ρ ν x t u v Y r L →
    ∀ ε : ℝ, 0 < ε → ∃ (Ω : Type) (_ : MeasurableSpace Ω)
      (μ : Measure Ω) (_ : IsFiniteMeasure μ) (w : Site → Ω → ℝ),
      μ.real Set.univ ≤ Split.U ν x t u v ∧
      (∀ y ∈ Y, excess ν x t u v y ≤ (∫ s, w y s ∂μ) + ε) ∧
      NearLeg.MarkedLaw μ w Y 3 r ρ.val (max (12*L) (Split.U ν x t u v))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Mark
end
