module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Floor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Regular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Terminal.Evaluation
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Terminal.Entry

/-! If each single-site exterior conditional fixes a test, the
joint exterior approximants converge. The finite deletion cost is
paid only with a fixed interior before taking the outer limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer

open Reference Reading Reading.Orbit MeasureTheory Finset Filter
open LocalTest
open scoped Classical ENNReal Topology RealInnerProductSpace

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} (hk : K.push q = q)
    {κ : ℝ} {S W : Finset Site} {i : Site}

omit [Nonempty A] in
theorem freeze (q : Letters A) (S : Finset Site) (x : ↥({i} : Finset Site) → A)
    (a : (↥S → A) → ℝ) :
    ∃ g : (↥(S.erase i) → A) → ℝ, cut {i} x ((Hilbert.tests q).expand (S.erase i) g) =
      cut {i} x ((Hilbert.tests q).expand S a) := by
  let restore (y : ↥(S.erase i) → A) (u : ↥S) :=
    if hv : u.val = i then x ⟨i,mem_singleton_self _⟩
    else y ⟨u.val,mem_erase.mpr ⟨hv,u.property⟩⟩
  let g := a ∘ restore
  refine ⟨g,Lp.ext ?_⟩
  filter_upwards [cut_ae {i} x ((Hilbert.tests q).expand (S.erase i) g),
    cut_ae {i} x ((Hilbert.tests q).expand S a),Terminal.evaluate_word q (S.erase i) g,
    Terminal.evaluate_word q S a] with z hx hy hu hv
  rw [hx,hy,hu,hv]
  split
  · rename_i he
    refine congrArg a (funext fun u => ?_)
    unfold restore
    split
    · rename_i hi
      exact (congrFun he ⟨i,mem_singleton_self _⟩).symm.trans (congrArg z hi.symm)
    rfl
  rfl

theorem erase_bound (hκ : 0 ≤ κ) (h : Lower q κ) {f : Hilbert q} (hf : condition q i f = f)
    (S : Finset Site) :
    Real.sqrt κ * ‖f - (source hk).localize (S.erase i) f‖ ≤
      ‖f - (source hk).localize S f‖ := by
  let x : ↥({i} : Finset Site) → A := fun _ => Classical.choice inferInstance
  let a := fun y => (source hk).average S y f
  obtain ⟨g,hg⟩ := freeze q S x a
  let G := (Hilbert.tests q).expand (S.erase i) g
  have hb : ‖f - (source hk).localize (S.erase i) f‖ ≤ ‖f - G‖ := by
    rw [Sample.localize_apply]
    exact (source hk).best _ g f
  have hm : condition q i (f-G) = f-G := by
    rw [map_sub,hf,show condition q i G = G from condition_expand (notMem_erase _ _) g]
  refine (mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg _)).trans ?_
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [mul_pow,Real.sq_sqrt hκ]
  refine (fixed_floor hk hκ h x hm).trans ?_
  have he : cut {i} x (f-G) = cut {i} x (f-(source hk).localize S f) := by
    change LocalTest.restrict q {i} x (f-G) =
      LocalTest.restrict q {i} x (f-(source hk).localize S f)
    rw [map_sub,map_sub,Sample.localize_apply]
    exact congrArg (_ - ·) hg
  rw [he]
  exact pow_le_pow_left₀ (norm_nonneg _) (cut_le _ _ _) _

theorem excise_bound (hκ : 0 ≤ κ) (h : Lower q κ) {f : Hilbert q}
    (hf : ∀ i ∈ W, condition q i f = f) (S : Finset Site) :
    Real.sqrt κ ^ W.card * ‖f - (source hk).localize (S \ W) f‖ ≤
      ‖f - (source hk).localize S f‖ := by
  induction W using Finset.induction_on with
  | empty => simp
  | @insert i W hi ih =>
    rw [card_insert_of_notMem hi,pow_succ,mul_assoc,sdiff_insert]
    exact (mul_le_mul_of_nonneg_left
      (erase_bound hk hκ h (hf i (mem_insert_self ..)) (S \ W)) (by positivity)).trans
        (ih fun j hj => hf j (mem_insert_of_mem hj))

theorem excise_dist (hκ : 0 < κ) (h : Lower q κ) {f : Hilbert q}
    (hf : ∀ i ∈ W, condition q i f = f) (S : Finset Site) :
    dist ((source hk).localize (S \ W) f) f ≤
      ((Real.sqrt κ)^W.card)⁻¹ * dist ((source hk).localize S f) f := by
  rw [dist_comm,dist_eq_norm,dist_comm,dist_eq_norm,le_inv_mul_iff₀ (by positivity)]
  exact excise_bound hk hκ.le h hf S

theorem excise (f : regular hk) (hf : ∀ i ∈ W, condition q i f.val = f.val) :
    Tendsto (fun n => (source hk).localize (cubes.box n \ W) f.val) atTop (𝓝 f.val) := by
  obtain ⟨κ,hκ,h⟩ := K.positive
  have hq : Lower q κ := hk ▸ K.lower q hκ.le h
  have ht : Tendsto (fun n => (source hk).localize (cubes.box n) f.val) atTop (𝓝 f.val) :=
    f.property.1.1
  have hs := (tendsto_iff_dist_tendsto_zero.mp ht).const_mul ((Real.sqrt κ)^W.card)⁻¹
  rw [mul_zero] at hs
  exact tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
    (fun n => excise_dist hk hκ hq hf (cubes.box n)) hs)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer
end
