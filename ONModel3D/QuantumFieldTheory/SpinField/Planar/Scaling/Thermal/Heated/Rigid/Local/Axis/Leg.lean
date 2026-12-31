module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local.Conclusion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Maximum.Strength
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Higher.Pieces
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Expect
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Infrared.Record.Centre
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Center

/-! Insert one real spin outside the observation window. The signed coordinate changes
act on the outer pair and the observation center together. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress
open Stress.Fixed (Observable IsBoundedObservable)
open Detect (Row)
open NonGaussian (betaChi)
open NonGaussian.Bridge.Arm (readCharge)
open Length.Weak (level level_pos level_sq)
open Heat (cosine)
open Truncate (Strong high high_nonneg)
open Truncate.IR (response shiftedRead)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open scoped Topology

variable {ν μ : Collision.State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}
    {s : Sequence ν} {β C B N δ ε : ℝ} {a b x y z : Site}
    {K R r T n J k : ℕ} {l : Observable → ℝ}

open Truncate.IR (translated_reader)
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)

/-- A spin test at the far endpoint, paired with a test in local coordinates. -/
def leg (l : Observable → ℝ) (z y : Site) (X : Observable) : ℝ :=
  l (fun σ => X (moveSpin z σ) * (σ y).val 0)

theorem leg_reader (hl : Reader β T l) (hz : z ∈ box R) (hr : R+r ≤ T)
    (hy : (r:ℝ) < ‖y-z‖) : Reader β r (leg l z y) := by
  let Z : Observable := fun σ => (σ (y-z)).val 0
  have hZ : Continuous Z := by unfold Z; fun_prop
  have h := translated_reader hl hz hr
  have he : leg l z y = fun X => shiftedRead l z (fun σ => X σ * Z σ) := by
    funext X
    simp only [leg,shiftedRead,Z,Function.comp_def,moveSpin,add_sub_cancel]
  rw [he]
  refine ⟨fun X Y hX hY => ?_,fun a X hX => ?_,fun Λ hΛ X hX => ?_⟩
  · rw [← h.add (fun σ => X σ * Z σ) (fun σ => Y σ * Z σ) (hX.mul hZ) (hY.mul hZ)]
    exact congrArg _ (funext fun σ => add_mul (X σ) (Y σ) (Z σ))
  · rw [← h.smul a (fun σ => X σ * Z σ) (hX.mul hZ)]
    exact congrArg _ (funext fun σ => mul_assoc a (X σ) (Z σ))
  · have hu := h.update Λ hΛ (fun σ => X σ * Z σ) (hX.mul hZ)
    rw [average_mul hX.measurable hZ.measurable] at hu
    · exact hu
    · intro σ η
      have hh : y-z ∉ Λ := fun h => hy.not_ge (mem_box_norm.mp (hΛ h))
      unfold Z
      rw [show fillRegion Λ σ η (y-z) = σ (y-z) from dite_eq_right hh]

namespace Flip

theorem integral (hμ : Row β μ) (g : Flip) {X : Observable} (hX : Continuous X) :
    (∫ σ, X (σ ∘ act g) ∂μ.toMeasure) = ∫ σ, X σ ∂μ.toMeasure := by
  have he : act g = signedPermutation (Equiv.refl _) (Stress.direction ∘ fun i => !(g i)) := by
    funext u i
    cases hg : g i <;> simp [act,signedPermutation,Stress.direction,hg]
  rw [he]
  exact Stress.Fixed.integral_signedPermutation hμ.reflected.cubic _ _ hX.measurable

theorem cosine_act (g : Flip) (a b : Site) (σ : SpinConfiguration 2) :
    cosine (dipole a b) (σ ∘ act g) = cosine (dipole (act g a) (act g b)) σ := rfl

theorem response_act (hμ : Row β μ) (g : Flip) (a b : Site) (N : ℝ)
    {X : Observable} (hX : Continuous X) :
    response μ a b N (fun σ => X (σ ∘ act g)) =
      response μ (act g a) (act g b) N X := by
  have hq := integral hμ g (cosine (dipole a b)).continuous
  simp only [cosine_act] at hq
  have ht := integral hμ g (hX.mul (cosine (dipole (act g a) (act g b))).continuous)
  simp only [Pi.mul_apply,cosine_act,act_act] at ht
  rw [response,response,outer,outer,read_cosine,read_cosine,hq,ht,integral hμ g hX]

end Flip

/-- The same translated leg in a reflected coordinate system. -/
def oriented (l : Observable → ℝ) (z y : Site) (g : Flip) (X : Observable) :=
  leg l z y (fun σ => X (σ ∘ g.act))

def mean (μ : Collision.State) (X : Observable) := ∫ σ, X σ ∂μ.toMeasure

private theorem move_act (g : Flip) (z : Site) (σ : SpinConfiguration 2) :
    moveSpin (g.act z) (σ ∘ g.act) = (moveSpin z σ) ∘ g.act := by
  funext x
  simp only [moveSpin,Function.comp_apply,Flip.act_add,Flip.act_act]

theorem oriented_mean (hμ : Row β μ) (z y : Site) (g : Flip)
    {X : Observable} (hX : Continuous X) :
    oriented (mean μ) z y g X = leg (mean μ) (g.act z) (g.act y) X := by
  have hc : Continuous (fun σ : SpinConfiguration 2 => (σ (g.act y)).val 0) := by fun_prop
  have he := Flip.integral hμ g (X := fun σ => X (moveSpin (g.act z) σ) * (σ (g.act y)).val 0)
    ((hX.comp (continuous_move (g.act z))).mul hc)
  simpa only [oriented,leg,mean,move_act,Function.comp_apply,Flip.act_act] using he

theorem oriented_response (hμ : Row β μ) (a b : Site) (N : ℝ) (z y : Site) (g : Flip)
    {X : Observable} (hX : Continuous X) :
    oriented (response μ a b N) z y g X =
      leg (response μ (g.act a) (g.act b) N) (g.act z) (g.act y) X := by
  have hc : Continuous (fun σ : SpinConfiguration 2 => (σ (g.act y)).val 0) := by fun_prop
  have he := Flip.response_act hμ g a b N
    (X := fun σ => X (moveSpin (g.act z) σ) * (σ (g.act y)).val 0)
    ((hX.comp (continuous_move (g.act z))).mul hc)
  simpa only [oriented,leg,move_act,Function.comp_apply,Flip.act_act] using he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local
end
