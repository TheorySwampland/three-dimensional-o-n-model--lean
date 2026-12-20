module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.Frame

/-! Moving a mirror between two compactly supported tests at a fixed
delay. The extra normal and tangent parameters occur only in the operators. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation

open MeasureTheory Filter QFTInfra.Foundation
open Reconstruction Set
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (FieldMirror PacketNormal clusterTensor clusterTensor_apply translateTest translateTest_apply)
open scoped InnerProductSpace ComplexConjugate

variable {N : ℕ+} {M : MomentFamily N} {m : FieldMirror} {n τ c : Point 2}
  {k l : ℕ} {f : Test 2 k} {g : Test 2 l}

/-- All points of the first test lie strictly to the left of the mirror
through c, while the second test shifted by 2c lies strictly to the right. -/
structure Gap (m : FieldMirror) (c : Point 2) (f : Test 2 k) (g : Test 2 l) : Prop where
  left : ∀ x ∈ tsupport ⇑f, ∀ i, m.level (x i) < m.level c
  right : ∀ x ∈ tsupport ⇑g, ∀ i, -m.level c < m.level (x i)

theorem Gap.first_support (hn : PacketNormal m n) (h : Gap m c f g) :
    tsupport ⇑(reflect m.reflect (translateTest c f)) ⊆ half m k := by
  let T (x : Config 2 k) (i : Fin k) := m.reflect (x i) + c
  have hc : Continuous T := continuous_pi fun i =>
    (m.reflect.continuous.comp (continuous_apply i)).add continuous_const
  have hs : tsupport ⇑(reflect m.reflect (translateTest c f)) ⊆ T ⁻¹' tsupport ⇑f := by
    apply closure_minimal _ ((isClosed_tsupport _).preimage hc)
    intro x hx
    apply subset_tsupport
    intro hz
    apply hx
    rw [reflect_apply,translateTest_apply]
    change conj (f (T x)) = 0
    rw [show f (T x) = 0 from hz,map_zero]
  intro x hx i
  have hi := h.left _ (hs hx) i
  change m.level (m.reflect (x i) + c) < m.level c at hi
  rw [hn.level_add,hn.level_reflect] at hi
  change 0 < m.level (x i)
  linarith

theorem Gap.second_support (hn : PacketNormal m n) (h : Gap m c f g) :
    tsupport ⇑(translateTest (-c) g) ⊆ half m l := by
  let T : Config 2 l ≃ₜ Config 2 l := Homeomorph.addRight (fun _ => -c)
  have he : ⇑(translateTest (-c) g) = ⇑g ∘ T := funext (translateTest_apply _ _)
  rw [he,tsupport_comp_eq_preimage]
  intro x hx i
  have hi := h.right (T x) hx i
  change -m.level c < m.level (x i + -c) at hi
  rw [hn.level_add,hn.level_neg] at hi
  change 0 < m.level (x i)
  linarith

def Gap.first (hn : PacketNormal m n) (h : Gap m c f g) (a : Fin k → Fin N) :
    HalfWord N (half m) := ⟨k,a,_,h.first_support hn⟩

def Gap.second (hn : PacketNormal m n) (h : Gap m c f g) (b : Fin l → Fin N) :
    HalfWord N (half m) := ⟨l,b,_,h.second_support hn⟩

theorem Gap.matrix (hn : PacketNormal m n) (h : Gap m c f g) (hr : Reflected M m)
    (a : Fin k → Fin N) (b : Fin l → Fin N) (d : offsets m.reflect (half m)) :
    ⟪hr.gram.vector (h.first hn a), hr.translate d (hr.gram.vector (h.second hn b))⟫_ℂ =
      M (k+l) (Fin.append a b) (clusterTensor f g (c+c+d.val)) := by
  rw [hr.translate_matrix]
  change M (k+l) (Fin.append a b)
    (clusterTensor (reflect m.reflect (reflect m.reflect (translateTest c f)))
      (translateTest (-c) g) d.val) = _
  apply hr.invariant _ _ c
  intro x
  have hin (x : Point 2) : m.reflect (m.reflect x) = x := hr.involutive x
  simp only [clusterTensor_apply,reflect_apply,hin,starRingEnd_self_apply,translateTest_apply]
  congr 2
  funext j
  abel

theorem Gap.matrix_time (hn : PacketNormal m n) (hτ : m.level τ = 0)
    (h : Gap m c f g) (hr : Reflected M m)
    (a : Fin k → Fin N) (b : Fin l → Fin N) (u v : ℝ) (hu : 0 ≤ u) :
    ⟪hr.gram.vector (h.first hn a), hr.time (normal hn) u hu
      (hr.translate (tangent hn hτ v) (hr.gram.vector (h.second hn b)))⟫_ℂ =
      M (k+l) (Fin.append a b) (clusterTensor f g (c+c+(u • n + v • τ))) := by
  rw [ReflectedSpace.time,← hr.translate_add]
  exact h.matrix hn hr a b _

theorem level_bound (m : FieldMirror) (hf : HasCompactSupport ⇑f) :
    ∀ᶠ a : ℝ in atTop, ∀ x ∈ tsupport ⇑f, ∀ i, |m.level (x i)| < a := by
  let U (x : Config 2 k) (i : Fin k) := m.level (x i)
  have hU : Continuous U := continuous_pi fun i => m.continuous_level.comp (continuous_apply i)
  obtain ⟨C,hC⟩ := (show IsCompact (tsupport ⇑f) from hf).exists_bound_of_continuousOn
    hU.continuousOn
  filter_upwards [eventually_gt_atTop C] with a ha x hx i
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm (U x) i).trans_lt ((hC x hx).trans_lt ha)

theorem Gap.eventually (hn : PacketNormal m n) {i : Fin 3} (hm : m.level (axis i) = 1)
    (hf : HasCompactSupport ⇑f) (hg : HasCompactSupport ⇑g) :
    ∀ᶠ a : ℝ in atTop, Gap m (a • axis i) f g := by
  filter_upwards [level_bound m hf, level_bound m hg] with a ha hb
  have he : m.level (a • axis i) = a := by rw [hn.level_smul,hm,mul_one]
  constructor
  · intro x hx i
    rw [he]
    exact (abs_lt.mp (ha x hx i)).2
  · intro x hx i
    rw [he]
    exact (abs_lt.mp (hb x hx i)).1

open ConstructiveQFT.Model.Ising3D.ScalingLimit (negativeDiagonalFieldMirror diagonalFieldMirror)

/-- One delay serves both diagonal half-planes. This also works for a
finite family of pairs by applying `Filter.eventually_all`. -/
theorem gap_diagonals {i j : Fin 3} (hij : i ≠ j)
    (hf : HasCompactSupport ⇑f) (hg : HasCompactSupport ⇑g) :
    ∀ᶠ a : ℝ in atTop, Gap (negativeDiagonalFieldMirror i j hij) (a • axis i) f g ∧
      Gap (diagonalFieldMirror i j hij) (a • axis i) f g :=
  (Gap.eventually (i := i) (plus_forward hij)
    (by simp [negativeDiagonalFieldMirror,axis,hij.symm]) hf hg).and
  (Gap.eventually (i := i) (minus_forward hij)
    (by simp [diagonalFieldMirror,axis,hij.symm]) hf hg)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation
end
