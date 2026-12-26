module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Pencil.Compact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Pencil.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Pencil.Meeting
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Pencil.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Branch.Simple

/-! A single vanishing square forces the limiting pencil to be affine
in the marked positive source. The disk for continuation is chosen
only after taking the coefficient limit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Pencil

open Critical Collision Branch Filter
open scoped Topology

variable {ι : Type*} {L : Filter ι} {μ : FieldLaw 2} {A : Source}
  {f : ι → RealTest} {c : Data} {C : ℝ}

theorem entire_value (hm : RegularLaw μ) (ha : Valid A) {u : RealTest} (hu : Window u) :
    Entire (value (coeff μ A u)) := by
  obtain ⟨_, hC, hb⟩ := bound_self hm ha hu
  exact hb.entire hC

theorem ray_zero (hm : RegularLaw μ) (ha : Valid A) {u : RealTest} (hu : Window u)
    (w : ℂ) : value (coeff μ A u) (w,0) = series μ A w := by
  simpa only [vary, zero_smul, add_zero, ray, Complex.ofReal_zero, zero_mul] using
    ray_eq hm ha hu le_rfl w

variable [L.NeBot]

theorem Tracks.bounded (ht : Tracks L μ A f c) (hm : RegularLaw μ) (ha : Valid A)
    (hf : ∀ i, Window (f i)) : ∃ C, Control c C ‖c 0 1‖ := by
  have hu := ht.price.eventually_le_const (lt_add_one _)
  exact ⟨_, ht.control hm ha (Eventually.of_forall hf)
    (le_max_left _ (‖c 0 1‖ + 1)) (hu.mono fun _ hi => hi.trans (le_max_right ..))⟩

theorem Tracks.converges (ht : Tracks L μ A f c) (hm : RegularLaw μ) (ha : Valid A)
    (hf : ∀ i, Window (f i)) :
    TendstoLocallyUniformly (fun i => value (coeff μ A (f i))) (value c) L :=
  ht.value_tendsto hm ha (Eventually.of_forall hf) (ht.price.eventually_le_const (lt_add_one _))

theorem Tracks.thin (ht : Tracks L μ A f c) (hm : RegularLaw μ) (ha : Valid A)
    (hf : ∀ i, Window (f i))
    (hs : Tendsto (fun i => moment μ [f i, f i] [A 1, A 1]) L (𝓝 0)) : Thin c := by
  obtain ⟨_,hc⟩ := ht.bounded hm ha hf
  refine hc.thin (tendsto_nhds_unique (ht 0 2) ?_)
  simpa only [coeff, word, List.replicate_succ, List.replicate_zero, List.nil_append,
    Nat.zero_add, zero_div] using
    hs.div_const (((0 : ℕ).factorial : ℂ) * (2 : ℕ).factorial * (2 : ℕ).factorial)

theorem Tracks.affine (ht : Tracks L μ A f c) (hm : RegularLaw μ) (ha : Valid A)
    (hf : ∀ i, Window (f i)) (hs : Thin c) :
    value c = Branch.affine (series μ A) (row c 1) := by
  obtain ⟨_,hc⟩ := ht.bounded hm ha hf
  rw [hs.value_eq hc.bound hc.nonneg, ht.row_zero]

theorem Tracks.regular (ht : Tracks L μ A f c) (hm : RegularLaw μ) (ha : Valid A)
    (hf : ∀ i, Window (f i)) : Differentiable ℂ (row c 1) := by
  obtain ⟨_,hc⟩ := ht.bounded hm ha hf
  exact hc.bound.row_entire hc.nonneg _

theorem Tracks.nonzero (ht : Tracks L μ A f c) (hm : RegularLaw μ) (ha : Valid A)
    (hf : ∀ i, Window (f i)) {m : ℕ} {z : ℂ} (hC : 0 < C)
    (hl : ∀ᶠ i in L, C ≤ ‖slope μ A m z (f i)‖) :
    iteratedDeriv m (fun w => w * row c 1 w) z ≠ 0 := by
  have hs := ht.slope_tendsto hm ha (Eventually.of_forall hf)
    (ht.price.eventually_le_const (lt_add_one _)) m z
  exact norm_pos_iff.mp (hC.trans_le (ge_of_tendsto hs.norm hl))

theorem Tracks.simple (ht : Tracks L μ A f c) (hm : RegularLaw μ) (ha : Valid A)
    (hf : ∀ i, Window (f i)) (hs : Thin c) (hp : 0 < first μ A)
    (hnear : ∀ i, ∀ᶠ t in 𝓝[>] (0:ℝ), multiplicity μ A ≤ multiplicity μ (vary A (f i) t))
    (hsl : iteratedDeriv (multiplicity μ A - 1) (fun w => w * row c 1 w) (position μ A) ≠ 0) :
    multiplicity μ A = 1 := by
  obtain ⟨ho,hj,hn⟩ := order_spec (series_entire hm ha) (series_zero hm ha |>.trans_ne one_ne_zero)
    (at_position hm ha hp)
  change 0 < multiplicity μ A at ho
  let m := multiplicity μ A - 1
  have he : multiplicity μ A = m+1 := (Nat.sub_add_cancel ho).symm
  have hl := ray_tendsto (ht.converges hm ha hf)
  rw [ht.affine hm ha hf hs] at hl
  have hd : Differentiable ℂ (fun w => w * row c 1 w) :=
    differentiable_id.mul (ht.regular hm ha hf)
  have heq : ray (Branch.affine (series μ A) (row c 1)) =
      Branch.affine (series μ A) (fun w => w * row c 1 w) := by
    funext p
    simp only [ray,Branch.affine,mul_assoc]
  rw [heq] at hl
  have hz (i : ι) : jet m (ray (value (coeff μ A (f i)))) (position μ A,0) = 0 := by
    have h := jet_ray_eq hm ha (hf i) (le_refl (0:ℝ)) m (position μ A)
    simp only [vary,zero_smul,add_zero,Complex.ofReal_zero] at h
    exact h.trans (hj _ (show m < multiplicity μ A by omega))
  have hzero (j) (hle : j ≤ m) : iteratedDeriv j (series μ A) (position μ A) = 0 :=
    hj _ (show j < multiplicity μ A by omega)
  have htop : iteratedDeriv (m+1) (series μ A) (position μ A) ≠ 0 := he ▸ hn
  have hr := Branch.simple (fun i => entire_ray (entire_value hm ha (hf i)))
    (series_entire hm ha) hd hzero htop hsl hz hl
    (fun i => meet_jet hm ha (hf i) hp ((hnear i).mono fun _ h =>
      lt_of_lt_of_le (show m < multiplicity μ A by omega) h))
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Pencil
