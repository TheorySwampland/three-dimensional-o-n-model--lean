module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Clamp.Inner.Sites.Forecast
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Clamp.Inner.Sandwich
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Magnetic.Factor
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Rows.Upgrade

/-! The coefficient of the actual outer row sandwich is the conditional
core form of the nested table, with the two outer label denominators. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Clamp.Inner.Sites

open Matrix MeasureTheory UniqueCFT.Entropy Loop.Time.Light InnerProductSpace
open Plane (block)
open Plane.Bridge (Config)
open Entry (Head Rim head rim observe)
open Recovery.Block.Variation (cell)
open scoped Kronecker

local notation "Pattern" => UniqueCFT.Entropy.Pattern

variable (ν : ProbabilityMeasure Config) {A C B D : Finset Sweep.Site}
    (hAC : A ⊆ C) (hCB : C ⊆ B) (k : ℕ)

private theorem outer_kernel (w : Head A C k) (y : Rim C B k) (z : Rim B D k) :
    Clamp.kernel ν.toMeasure (head B D k) z ((coreCoordinates hAC hCB k).symm (w,y)) =
      table ν A C B D k w (y,z) / massZ (table ν A C B D k) z := by
  let e := coreCoordinates hAC hCB k
  have he (σ : Config) : e (observe (block k B) σ) = (head A C k σ,rim C B k σ) := rfl
  rw [Clamp.kernel,massZ_cell ν k]
  congr 1
  change ν.toMeasure.real (cell (head B D k) (e.symm (w,y),z)) = _
  congr 1
  ext σ
  simp only [cell,Set.mem_ofPred_eq,Set.mem_inter_iff,outside,head,Prod.mk.injEq]
  rw [Equiv.eq_symm_apply,he]
  simp only [head,Prod.mk.injEq,and_assoc]

private theorem conjugate_nested (T : Matrix (Pattern (block k A)) (Pattern (block k A)) ℂ) :
    let f := (coreCoordinates hAC hCB k).trans (Equiv.prodAssoc _ _ _)
    (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ f.symm).conjStarAlgEquiv
      (Wave.rows (Rim A C k × Rim C B k) T) = Wave.onRegion (Plane.block_mono le_rfl (hAC.trans hCB)) T := by
  let f := (coreCoordinates hAC hCB k).trans (Equiv.prodAssoc _ _ _)
  let h := Plane.block_mono (le_refl k) (hAC.trans hCB)
  let g := rimCoordinates hAC hCB k
  have hf (w : Pattern (block k B)) : f w = (Wave.restrictBits h w,g (Wave.rest _ w)) := rfl
  change (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ f.symm).conjStarAlgEquiv (Wave.rows _ T) = _
  rw [Wave.rows,Wave.conjugate_reindex f,Wave.onRegion]
  congr 1
  ext p q
  simp only [Matrix.submatrix_apply,Matrix.of_apply,Matrix.kronecker_apply,hf,Matrix.one_apply,g.injective.eq_iff]

private theorem nested_form {X U Y : Type} [Fintype X] [Fintype U] [Fintype Y]
    [DecidableEq X] [DecidableEq U] [DecidableEq Y] (T : Matrix X X ℂ)
    (m n : Matrix X (U × Y) ℂ) :
    inner ℂ (Wave.embed m) (Wave.rows (U × Y) T (Wave.embed n)) =
      ∑ y, ∑ u, form T (WithLp.toLp 2 fun x => m x (u,y)) (WithLp.toLp 2 fun x => n x (u,y)) := by
  rw [Wave.rows_embed,PiLp.inner_apply,Fintype.sum_prod_type_right,Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun u _ => ?_
  simp only [Wave.embed,form,PiLp.inner_apply,RCLike.inner_apply,ofLp_toEuclideanCLM,
    Matrix.mulVec_apply_eq_sum,Matrix.mul_apply]

set_option maxHeartbeats 800000 in
theorem insertionCoefficient_eq {I : Type} [DecidableEq I] (b : Head B D k → I)
    {r : ℝ} (hr : 0 < r) (T : Matrix (Pattern (block k A)) (Pattern (block k A)) ℂ)
    (z : Rim B D k) (i j : I) :
    let p := table ν A C B D k
    let m := Clamp.kernel ν.toMeasure (head B D k) z
    let h := Plane.block_mono (le_refl k) (hAC.trans hCB)
    let M := (toEuclideanCLM (𝕜 := ℂ) (n := Pattern (block k B))).symm (Wave.onRegion h T)
    insertionCoefficient ν k b r M z i j =
      coefficient (massZ p) p T (signal hAC hCB k b i) (signal hAC hCB k b j) z /
        (Clamp.mass m (fun x => b (x,z)) i + r : ℝ) / (Clamp.mass m (fun x => b (x,z)) j + r : ℝ) := by
  let p := table ν A C B D k
  let m := Clamp.kernel ν.toMeasure (head B D k) z
  let p₀ := Clamp.joint ν.toMeasure (head B D k) (fun _ => ((),()))
  let h := Plane.block_mono (le_refl k) (hAC.trans hCB)
  let M := (toEuclideanCLM (𝕜 := ℂ) (n := Pattern (block k B))).symm (Wave.onRegion h T)
  let d (l : I) := ((Clamp.mass m (fun x => b (x,z)) l + r : ℝ) : ℂ)
  let v (l : I) := coreVector p₀ b (fun _ => 1) z l
  have hk : conditional p₀ = Clamp.kernel ν.toMeasure (head B D k) :=
    Clamp.kernel_eq ν.toMeasure (Entry.measurable_head _ _ _) measurable_const
  have hv (l : I) (x : Pattern (block k B)) : v l x =
      (Redraw.flag l (b (x,z)) : ℂ) * (Real.sqrt (m x) : ℂ) := by
    simp only [v,coreVector,one_mul,m,hk]
    exact mul_comm _ _
  let e := coreCoordinates hAC hCB k
  let f := e.trans (Equiv.prodAssoc _ _ _)
  let L := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ f.symm
  let N (l : I) : Matrix (Pattern (block k A)) (Rim A C k × Rim C B k) ℂ :=
    .of fun x w => signal hAC hCB k b l (x,w.1) (w.2,z) * (Real.sqrt (p (x,w.1) (w.2,z)) : ℂ)
  let c : ℂ := ((Real.sqrt (massZ p z) : ℝ) : ℂ)⁻¹
  have hV (l : I) : L (c • Wave.embed (N l)) = v l := by
    ext x
    obtain ⟨⟨w,y⟩,rfl⟩ := e.symm.surjective x
    rw [hv]
    have hfx : f (e.symm (w,y)) = (w.1,w.2,y) := by simp [f]
    change c * (N l) (f (e.symm (w,y))).1 (f (e.symm (w,y))).2 = _
    have hw : m (e.symm (w,y)) = p w (y,z) / massZ p z := outer_kernel ν hAC hCB k w y z
    rw [hfx,hw,Real.sqrt_div (show 0 ≤ p w (y,z) from table_nonneg ν k w (y,z)),Complex.ofReal_div]
    change (Real.sqrt (massZ p z) : ℂ)⁻¹ *
      ((Redraw.flag l (b (e.symm (w,y),z)) : ℂ) * (Real.sqrt (p w (y,z)) : ℂ)) = _
    rw [div_eq_mul_inv,mul_comm ((Real.sqrt (massZ p z) : ℂ)⁻¹),mul_assoc]

  have hM : L.conjStarAlgEquiv (Wave.rows _ T) = toEuclideanCLM (𝕜 := ℂ) (n := Pattern (block k B)) M :=
    (conjugate_nested hAC hCB k T).trans (StarAlgEquiv.apply_symm_apply _ _).symm
  have hm : 0 ≤ massZ p z := Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun w _ => table_nonneg ν k w (y,z)
  have hcc : coreCoefficient p₀ b M (fun _ => 1) (fun _ => 1) z i j =
      coefficient (massZ p) p T (signal hAC hCB k b i) (signal hAC hCB k b j) z := by
    change inner ℂ (v i) (toEuclideanCLM (𝕜 := ℂ) (n := Pattern (block k B)) M (v j)) = _
    rw [← hV i,← hV j,← hM,LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,L.symm_apply_apply,L.inner_map_map,
      map_smul,inner_smul_left,inner_smul_right,nested_form]
    have hJ : (∑ y : Rim C B k, ∑ u : Rim A C k,
        form T (WithLp.toLp 2 fun x => N i x (u,y)) (WithLp.toLp 2 fun x => N j x (u,y))) =
        jointCoefficient p T (signal hAC hCB k b i) (signal hAC hCB k b j) z := rfl
    rw [hJ]
    simp only [c,map_inv₀,Complex.conj_ofReal,coefficient]
    have hn : (Real.sqrt (massZ p z) : ℂ) * (Real.sqrt (massZ p z) : ℂ) = (massZ p z : ℂ) := by
      rw [← Complex.ofReal_mul,Real.mul_self_sqrt hm]
    rw [div_eq_mul_inv,← hn,_root_.mul_inv_rev]
    ring
  have hGram := joint_coreCoefficient ν (Entry.measurable_head B D k)
    (measurable_const (a := ((),()))) b hr M (fun _ => 1) (fun _ => 1) z i j
  change _ = (_ : ℂ) / d i / d j
  rw [← hcc]
  change insertionCoefficient ν k b r M z i j = _
  have hdec : decorated M (fun _ => 1) (fun _ => 1) = fun _ : Rim B D k => M := by
    funext u
    simp only [decorated,star_one,Matrix.diagonal_one,Matrix.one_mul,Matrix.mul_one]
  rw [hdec] at hGram
  change coreCoefficient p₀ b M (fun _ => 1) (fun _ => 1) z i j =
    insertionCoefficient ν k b r M z i j * d i * d j at hGram
  rw [hGram]
  have hd (l : I) : d l ≠ 0 := Complex.ofReal_ne_zero.mpr
    (add_pos_of_nonneg_of_pos (Clamp.mass_nonneg (kernel_head_nonneg ν k z) _ _) hr).ne'
  rw [mul_right_comm _ (d i) (d j),mul_div_cancel_right₀ _ (hd i),mul_div_cancel_right₀ _ (hd j)]

set_option maxHeartbeats 400000 in
theorem rimCoefficient {Q A C B D : Rows.Sites} (hQA : ∀ i, Q i ⊆ A i)
    (hAC : ∀ i, A i ⊆ C i) (hCB : ∀ i, C i ⊆ B i) {d k : ℕ → ℕ} (hd : d ≤ k)
    {I : Type} [DecidableEq I] (b : ∀ i, Head (B i) (D i) (k i) → I) (i j : I)
    {r : ℝ} (hr : 0 < r) (T : Rows.Table (Rows.low Q d)) (p : Index) (z : Rim (B p.1) (D p.1) (k p.1)) :
    let q := table ν (A p.1) (C p.1) (B p.1) (D p.1) (k p.1)
    let T' := (Rows.raise hQA hd T).matrix p
    let m := Clamp.kernel ν.toMeasure (head (B p.1) (D p.1) (k p.1)) z
    Rows.rimCoefficient ν k b (Rows.raise (fun t => (hQA t).trans ((hAC t).trans (hCB t))) hd T) i j r p z =
      coefficient (massZ q) q T' (signal (hAC p.1) (hCB p.1) (k p.1) (b p.1) i)
        (signal (hAC p.1) (hCB p.1) (k p.1) (b p.1) j) z /
        (Clamp.mass m (fun x => b p.1 (x,z)) i + r : ℝ) / (Clamp.mass m (fun x => b p.1 (x,z)) j + r : ℝ) := by
  let hQ := Plane.block_mono (hd p.1) (hQA p.1)
  let hB := Plane.block_mono (le_refl (k p.1)) ((hAC p.1).trans (hCB p.1))
  let R := fun t => (hQA t).trans ((hAC t).trans (hCB t))
  let E := (toEuclideanCLM (𝕜 := ℂ) (n := Pattern (block (k p.1) (B p.1)))).symm
  have he : (Rows.raise R hd T).matrix p = E (Wave.onRegion hB ((Rows.raise hQA hd T).matrix p)) :=
    congrArg E (Edge.onRegion_trans hQ hB (T.matrix p)).symm
  simp only [Rows.rimCoefficient]
  rw [show (Rows.raise _ hd T).matrix p = _ from he]
  exact insertionCoefficient_eq ν (hAC p.1) (hCB p.1) (k p.1) (b p.1) hr _ z i j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Clamp.Inner.Sites
end
