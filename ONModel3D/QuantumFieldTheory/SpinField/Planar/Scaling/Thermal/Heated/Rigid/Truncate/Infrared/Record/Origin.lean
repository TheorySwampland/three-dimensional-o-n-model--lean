module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Infrared.Record.Translation

/-! The dipole trace at a record does not depend on the choice of its center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.IR.Scale

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry Stress.Insertion.Radial
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed (Observable IsBoundedObservable)
open Detect (Row gibbsAverage)
open Dose.Leg (Geometry Magnetic)
open scoped Topology InnerProductSpace

variable {S : LatticeFamily} {Q : FieldLaw 2} {μ : Crossing.Spectrum} {Δ e h d γ : ℝ}

open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

variable (m : Scale S Q Δ) (r : Bond.Radial Q Δ μ) (hd : RadialData r e)
    {W : Ultrafilter ℕ} {l : ℕ → Observable → ℝ} {x y : Magnetic r.K Δ}

open Dose.Neutral.Dipole (plain)

variable {K : Kernel 2}

/-- Translating the center of a sufficiently small antipodal dipole leaves the trace unchanged. -/
def Intrinsic (x : Magnetic K Δ) : Prop :=
  ∀ v w : Point 2, v ≠ 0 → radius v < 1/3 → ‖w‖ < 1/3 →
    Good (![v+w,-v+w] : Config 2 2) →
    ⟪x,plain K Δ ![v+w,-v+w]⟫_ℝ = ⟪x,plain K Δ ![v,-v]⟫_ℝ

private theorem reverse_pair {v w : Point 2} (hp : Good (![v+w,-v+w] : Config 2 2)) :
    Good (![v-w,-v-w] : Config 2 2) := by
  let P : Config 2 2 := ![v+w,-v+w]
  let f : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have he : (![v-w,-v-w] : Config 2 2) = fun j => -P (f j) := by
    funext j
    fin_cases j <;> simp [P,f] <;> abel
  rw [he]
  exact ⟨fun _ _ h => f.injective (hp.1 (neg_injective h)),
    fun j => neg_ne_zero.mpr (hp.2.1 (f j)),
    fun j => (radius_neg _).trans_lt (hp.2.2 (f j))⟩

include hd in
theorem intrinsic (hl : Regularity m.u m.β l) (hW : (W : Filter ℕ) ≤ atTop)
    (hx : m.Represents r l W x) (hx' : Eigen (magneticExtension r.K) Δ (95/32) x) :
    Intrinsic x := by
  intro v w hv hv' hw hp
  have ha := radius_pos hv
  have hu : radius ((radius v)⁻¹ • v) = 1 := by
    rw [radius_smul (inv_pos.mpr ha).le,inv_mul_cancel₀ ha.ne']
  have hX := Dose.Neutral.Dipole.antipodal hu ha (hv'.trans (by norm_num))
  rw [smul_inv_smul₀ ha.ne'] at hX
  have hY := reverse_pair hp
  have hxy : ∀ j : Fin 2, ![v,-v] j = w + ![v-w,-v-w] j := by
    intro j
    fin_cases j <;> simp
  have hpx : ∀ j : Fin 2, ![v+w,-v+w] j = ![v,-v] j + w := by
    intro j
    fin_cases j <;> rfl
  have h := m.translation r hd hl hW hx hx' hX hY hp (hw.trans (by norm_num)) hxy hpx
  rw [plain,plain,inner_add_right,inner_add_right,h ![0,0],h ![1,1]]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.IR.Scale
end
