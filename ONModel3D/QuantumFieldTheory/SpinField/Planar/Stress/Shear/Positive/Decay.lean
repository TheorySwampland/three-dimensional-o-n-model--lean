module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Positive.Turn

/-! If the shear coefficient vanishes, the even part of any pair
with fixed separation is independent of its orientation and common
center to third order, in the magnetic radial norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Positive

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter Stress.Geometry Matrix
open scoped Topology RealInnerProductSpace

open MeasureTheory Scaling NonGaussian QFTInfra.Field.CorrelationFunction
open Insertion.Radial (Space Good Word state vector pairing inner_vector)

variable {K : Kernel 2} {Δ B h : ℝ} {μ : FieldLaw 2}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}


variable {p q x y a b : Point 2}

/-- Agreement of two even pairs through order three. -/
def Agrees (K : Kernel 2) (Δ : ℝ) (p q x y : Point 2) : Prop :=
  Tendsto (change K Δ p q x y) (𝓝[>] 0) (𝓝 0)

theorem Agrees.symm (h : Agrees K Δ p q x y) : Agrees K Δ x y p q := by
  have ht := (show Tendsto _ _ _ from h).neg
  rw [neg_zero] at ht
  exact ht.congr (fun _ => by rw [change, change, ← smul_neg, neg_sub])

theorem Agrees.trans (h : Agrees K Δ p q x y) (h' : Agrees K Δ x y a b) :
    Agrees K Δ p q a b := by
  have ht := (show Tendsto _ _ _ from h).add h'
  rw [add_zero] at ht
  exact ht.congr (fun _ => by simp only [change, ← smul_add, sub_add_sub_cancel])

theorem agrees_north (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (hb : Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 0)) {r : ℝ} (hr : 0 < r)
    (u : Direction) :
    Agrees K Δ (r • u.val) (-(r • u.val)) (r • north.val) (-(r • north.val)) := by
  obtain ⟨w, hu, hn⟩ := common_north u
  exact Agrees.trans (change_zero hc hb hr hu) (Agrees.symm (change_zero hc hb hr hn))

theorem agrees_center (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hb : Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 0))
    (hp : Proper p q) :
    Agrees K Δ p q (radius (half p q) • north.val) (-(radius (half p q) • north.val)) := by
  have hr := radius_pos (half_ne hp.2.2)
  let u : Direction := ⟨(radius (half p q))⁻¹ • half p q, by
    rw [radius_smul (inv_pos.mpr hr).le, inv_mul_cancel₀ hr.ne']⟩
  have hu : radius (half p q) • u.val = half p q := smul_inv_smul₀ hr.ne' _
  have he := agrees_north (magneticExtension_conformal hν hS h) hb hr u
  rw [hu] at he
  exact Agrees.trans (change_center hν hS h hp.1 hp.2.1 hp.2.2) he

theorem agrees_of_length (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hb : Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 0))
    (hp : Proper p q) (hx : Proper x y) (he : radius (half p q) = radius (half x y)) :
    Agrees K Δ p q x y := by
  have h₁ := agrees_center hν hS h hb hp
  rw [he] at h₁
  exact h₁.trans (agrees_center hν hS h hb hx).symm

theorem agrees_turn (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hb : Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 0))
    (hp : Proper p q) (k : Fin 4) :
    Agrees K Δ ((turn k).mulVec p) ((turn k).mulVec q) p q :=
  agrees_of_length hν hS h hb (hp.turns k) hp (half_turn k p q)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Positive
end
