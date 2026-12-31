module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Plane
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Pair

/-! The real magnetic extension is reflection positive by passing one finite table of regularized half-space words to its point limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

namespace Spherical

open Critical MeasureTheory QFTInfra.Foundation Stress
open Critical.Interaction (Kernel)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ : ℝ}

open Filter Multiple.Expansion.Window
open QFTInfra.CFT.ScalarStressKernel
open Fixed.Construction.Mirror (frame frame_mulVec reflected_distinct)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (coordinateFieldMirror)
open scoped Topology Classical

abbrev Row := PositiveWord 2 (Fin 2)

def colors (w : Row) : Fin w.length → Fin 2 := Sum.elim id (fun _ => 0) ∘ w.label

def active (w : Row) (t : ℝ) : ℝ := if ∃ i A, w.label i = .inr A then 0 else t

def probe (w : Row) (m : ℕ) : Block := ⟨w.length,colors w,Rotation.probes w.point m⟩

theorem positive_support (w : Row) :
    ∀ᶠ m in atTop, ∀ j, Half ((probe w m).f j) := by
  filter_upwards [eventually_all.mpr fun j =>
    Rotation.radius_tendsto.eventually_lt_const (w.positive j)] with m hm j
  have he := Current.Lattice.Identify.bump_support (Rotation.probes_bump w.point m j)
  refine ⟨(isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) he,?_⟩
  intro x hx
  have ht := (dist_le_pi_dist x (w.point j) 0).trans (Metric.mem_closedBall.mp (he hx))
  rw [Real.dist_eq] at ht
  linarith only [(abs_le.mp ht).1,hm j]

theorem reflected_points (u v : Row) :
    Rotation.mirrorPair 0 u.point v.point = Fin.append (frame.mulVec ∘ u.point) v.point := by
  have he (x : Point 2) : (coordinateFieldMirror 0).reflect x = frame.mulVec x := by
    funext i
    rw [frame_mulVec]
    by_cases hi : i = 0 <;> simp [coordinateFieldMirror,hi]
  simp only [Rotation.mirrorPair,he,Function.comp_def]

theorem scalar_pair (h : RepresentsCompactMoments Q K) (hs : Smooth K) (u v : Row) :
    Tendsto (fun m => mixedMoment Q (((probe u m).map mirror).join (probe v m)).tests)
      atTop (𝓝 (K _ (Fin.append (colors u) (colors v))
        (Fin.append (frame.mulVec ∘ u.point) v.point))) := by
  rw [← reflected_points]
  have hx : Function.Injective (Rotation.mirrorPair 0 u.point v.point) :=
    (reflected_points u v).symm ▸ reflected_distinct u v
  have ht := bump_limit h hs (Fin.append (colors u) (colors v)) hx
    (fun m => Rotation.mirrorTest 0 (Rotation.probes u.point m) (Rotation.probes v.point m))
    (fun m => by
      simpa only [max_self] using Rotation.mirrorTest_bumps
        (Rotation.probes_bump u.point m) (Rotation.probes_bump v.point m) 0)
  exact ht

theorem scalar_label (w : Row) (hw : ¬ ∃ i A, w.label i = .inr A) :
    w.label = .inl ∘ colors w := by
  funext i
  simp only [Function.comp_apply,colors]
  cases he : w.label i with
  | inl _ => rfl
  | inr A => exact (hw ⟨i,A,he⟩).elim

theorem weighted_pair (K : Kernel 2) (u v : Row) (a b : ℝ) :
    active u a * active v b * K _ (Fin.append (colors u) (colors v))
      (Fin.append (frame.mulVec ∘ u.point) v.point) =
    a * b * reflectedPairing (magneticExtension K) u v := by
  let d := Fin.append (transform frame ∘ u.label) v.label
  change _ = a*b*magneticExtension K _ d (Fin.append (frame.mulVec ∘ u.point) v.point)
  by_cases hu : ∃ i A, u.label i = .inr A
  · rw [active,ite_eq_left hu]
    obtain ⟨i,A,hi⟩ := hu
    have he : d (i.castAdd v.length) = .inr (frame * A * frame.transpose) := by
      unfold d
      rw [Fin.append_left,Function.comp_apply,hi]
      rfl
    rw [magneticExtension_tensor K he,Pi.zero_apply,zero_mul,zero_mul,mul_zero]
  by_cases hv : ∃ i A, v.label i = .inr A
  · rw [active,active,ite_eq_left hv]
    obtain ⟨j,A,hj⟩ := hv
    have he : d (j.natAdd u.length) = .inr A := by
      unfold d
      rw [Fin.append_right,hj]
    rw [magneticExtension_tensor K he,Pi.zero_apply,mul_zero,zero_mul,mul_zero]
  have he : d = .inl ∘ Fin.append (colors u) (colors v) := by
    funext i
    unfold d
    cases i using Fin.addCases <;>
      simp only [Function.comp_apply,Fin.append_left,Fin.append_right]
    · rw [scalar_label u hu]
      rfl
    rw [scalar_label v hv]
    rfl
  rw [he,magneticExtension_spin,active,active,ite_eq_right hu,ite_eq_right hv]
  rfl

theorem extension_positive (hm : Collision.HasProducts Q) (h : RepresentsCompactMoments Q K)
    (hs : Smooth K) (hp : PlanePositive Q) : (magneticExtension K).IsReflectionPositive := by
  intro n w c
  let A (m : ℕ) : Table (Fin n) := ⟨fun i => probe (w i) m,fun i => active (w i) (c i)⟩
  have ht := tendsto_finsetSum Finset.univ fun i _ =>
    tendsto_finsetSum Finset.univ fun j _ => (scalar_pair h hs (w i) (w j)).const_mul
      (active (w i) (c i) * active (w j) (c j))
  simp only [weighted_pair] at ht
  apply ge_of_tendsto ht
  filter_upwards [eventually_all.mpr fun i => positive_support (w i)] with m hu
  exact plane_gram hm hp (A := A m) hu

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
