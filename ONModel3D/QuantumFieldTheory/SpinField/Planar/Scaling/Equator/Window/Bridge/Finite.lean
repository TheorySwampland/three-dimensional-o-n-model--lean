module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Equality

/-! The finite and full-volume bridge comparisons for the actual
white entropy. The bottom table in the finite statement may carry
several distinct labels at any one site. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge

noncomputable section

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram Finset
open NonGaussian (boxSum betaChi)
open NonGaussian.Threshold (betaChi_pos boxSum_pos)
open Ramp.White (Tag labels)
open Ramp (Panel)
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)
open UniqueCFT.Entropy (cmi)
variable {c : Site} {r m : ℕ} {Λ J S U : Finset Site} {H N M E C ν Q X : ℝ}
    {μ : ProbabilityMeasure (SpinConfiguration 2)} {L R Y : Panel} {D : Finset Tag}

def Limited (D : Finset Tag) (M : ℝ) : Prop :=
  (∀ j ∈ D, 0 ≤ j.2) ∧ ∀ x : Site, (∑ j ∈ D.filter (fun j => j.1 = x), j.2) ≤ M

theorem Limited.raise {T Z : ℝ} {F : Finset Tag} (h : Limited F T) (ht : T ≤ Z) : Limited F Z :=
  ⟨h.1,fun i => (h.2 i).trans ht⟩

theorem Limited.union {T Z : ℝ} {F G : Finset Tag} (h : Limited F T) (k : Limited G Z) :
    Limited (F ∪ G) (T+Z) := by
  refine ⟨fun j hj => (mem_union.mp hj).elim (h.1 j) (k.1 j),fun x => ?_⟩
  rw [filter_union]
  refine le_trans ?_ (add_le_add (h.2 x) (k.2 x))
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun j hj =>
    h.1 j (mem_filter.mp (mem_inter.mp hj).1).1)

theorem tags_limited {Y : Panel} {U : Finset Site} {T : ℝ}
    (hp : 0 ≤ T) (hy : Y.Fits U T) : Limited (tags Y) T := by
  constructor
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact (hy.2 i hi).1
  intro x
  by_cases hx : x ∈ Y.support
  · have h : (tags Y).filter (fun j => j.1 = x) = {(x,Y.weight x)} := by
      ext j
      constructor
      · intro hj
        obtain ⟨hj,he⟩ := mem_filter.mp hj
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
        change i = x at he
        simp [he]
      · intro hj
        rw [mem_singleton.mp hj]
        exact mem_filter.mpr ⟨mem_image_of_mem (fun i => (i,Y.weight i)) hx,rfl⟩
    rw [h,sum_singleton]
    exact (hy.2 x hx).2
  have h : (tags Y).filter (fun j => j.1 = x) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro j hj
    obtain ⟨hj,he⟩ := mem_filter.mp hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    change i = x at he
    exact hx (he ▸ hi)
  rw [h,sum_empty]
  exact hp

theorem table_price (hd : ∀ j ∈ D, j.1 ∈ Λ) (hx : 0 < X)
    (hv : Limited D M) (x : ↥Λ) : (table D X hd).price x ≤ 2 * (M/X) := by
  have hw : (table D X hd).price x = 2 *
      (∑ j : ↥D, if j.val.1 = x.val then j.val.2 else 0) / X := by
    rw [Channel.price,sum_filter,Fintype.sum_prod_type]
    rw [mul_sum,sum_div]
    refine sum_congr rfl fun j _ => ?_
    by_cases he : j.val.1 = x.val
    · have ht (i : Fin 2) : (table D X hd).atSite (j,i) = x := Subtype.ext he
      simp only [ht,ite_true,ite_eq_left he]
      simp only [table,Channel.paired,sum_const,card_univ,
        Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,
        Real.sq_sqrt (div_nonneg (hv.1 _ j.property) hx.le)]
      ring
    have ht (i : Fin 2) : (table D X hd).atSite (j,i) ≠ x := fun e =>
      he (congrArg (Subtype.val : ↥Λ → Site) e)
    simp [ht,he]
  rw [hw,sum_coe_sort D (fun j => if j.1 = x.val then j.2 else 0),← sum_filter,
    ← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hv.2 x.val) (by norm_num)) hx.le

theorem tags_apart (h : Disjoint L.support R.support) : Disjoint (tags L) (tags R) := by
  refine disjoint_left.mpr (fun j hj hk => ?_)
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
  obtain ⟨y,hy,he⟩ := mem_image.mp hk
  have e : y = x := congrArg Prod.fst he
  exact disjoint_left.mp h hx (e ▸ hy)

def panelUnit (P : Panel) (X Z : ℝ) : Panel :=
  ⟨P.support,fun i => P.weight i / X * Z⟩

theorem panelUnit_fits {T Z : ℝ} (hx : 0 < X) (hz : 0 < Z) (hp : T / X ≤ M / Z)
    (h : Y.Fits U T) : (panelUnit Y X Z).Fits U M := by
  refine ⟨h.1,fun i hi => ?_⟩
  obtain ⟨h₁,h₂⟩ := h.2 i hi
  exact ⟨mul_nonneg (div_nonneg h₁ hx.le) hz.le,
    (le_div_iff₀ hz).mp ((div_le_div_of_nonneg_right h₂ hx.le).trans hp)⟩

theorem panelUnit_panel (P : Panel) (X Z : ℝ) (hz : 0 < Z) (h : P.support ⊆ Λ) :
    panel (panelUnit P X Z) Z h = panel P X h := by
  have he : (fun i : ↥P.support => Real.sqrt (P.weight i.val / X * Z / Z)) =
      (fun i => Real.sqrt (P.weight i.val / X)) := by
    funext i
    rw [mul_div_cancel_right₀ _ hz.ne']
  exact congrArg (Channel.paired (fun i : ↥P.support => (⟨i.val,h i.property⟩ : ↥Λ))) he

theorem finite_cross_scaled (a : Calibration μ E C ν) (s : Scale E C ν N M m)
    (g : Ramp.Gap c r J) (hw : 1 / g.width ≤ N) (hr : 8*N ≤ r)
    (σ : SpinConfiguration 2) (hx : 0 < X) {T : ℝ} (hp : T / X ≤ M / boxSum μ r)
    (hl : L.Fits g.left.band T) (hu : R.Fits g.right.band T)
    (hv : Limited D T) (h₁ : Disjoint D (tags L)) (h₂ : Disjoint D (tags R))
    (hs : S ⊆ Λ) (hd : ∀ j ∈ D, j.1 ∈ Λ) (ht : move c (box (4*r)) ⊆ Λ)
    (hh : 1 ≤ H) (ho : ∃ K : Finset (Site × Site), S = K.biUnion rect ∧ (K.card : ℝ) ≤ Q) :
    cmi (Ramp.White.H (volumeLaw betaChi Λ 0 σ) X) L.read (labels S D) R.read ≤
      control C E M m r H Q L.support R.support (fun x y => miss μ S x y Λ) := by
  have hc : move c (box (2*r)) ⊆ Λ := by
    intro x hx
    exact ht (in_cube.mpr ((in_cube.mp hx).trans (by exact_mod_cast (show 2*r ≤ 4*r by omega))))
  have l := hl.1.trans ((band_cover g.left).trans hc)
  have u := hu.1.trans ((band_cover g.right).trans hc)
  have he := (g.side.mono_left hl.1).mono_right hu.1
  have hf := (Layout.of_table D X hd).excess_eq (Layout.of_panel L X l)
    (Layout.of_panel R X u) σ betaChi_pos.le hs h₁ h₂ (tags_apart he)
  rw [tags_read,tags_read] at hf
  rw [cmi_excess _ _ (Ramp.read_disjoint he)]
  refine hf.trans_le ?_
  have hz := boxSum_pos a.free r
  have hB (x) : (table D X hd).price x ≤ 2 * (M / boxSum μ r) :=
    (table_price hd hx hv x).trans (mul_le_mul_of_nonneg_left hp (by norm_num))
  have hi := finite_info_base (L := panelUnit L X (boxSum μ r))
    (R := panelUnit R X (boxSum μ r)) l u (table D X hd) a s g hw hr
    (panelUnit_fits hx hz hp hl) (panelUnit_fits hx hz hp hu)
    (fun _ => Real.sqrt_nonneg _) hB ht hh ho
  unfold Bridge.info at hi
  rw [panelUnit_panel L X _ hz l,panelUnit_panel R X _ hz u] at hi
  exact hi

theorem finite_cross (a : Calibration μ E C ν) (s : Scale E C ν N M m)
    (g : Ramp.Gap c r J) (hw : 1 / g.width ≤ N) (hr : 8*N ≤ r)
    (hl : L.Fits g.left.band M) (hu : R.Fits g.right.band M)
    (hv : Limited D M) (h₁ : Disjoint D (tags L)) (h₂ : Disjoint D (tags R))
    (hs : S ⊆ Λ) (hd : ∀ j ∈ D, j.1 ∈ Λ) (ht : move c (box (4*r)) ⊆ Λ)
    (hh : 1 ≤ H) (ho : ∃ K : Finset (Site × Site), S = K.biUnion rect ∧ (K.card : ℝ) ≤ Q) :
    cmi (Ramp.White.H (XY.freeLaw betaChi Λ) (boxSum μ r)) L.read (labels S D) R.read ≤
      control C E M m r H Q L.support R.support (fun x y => miss μ S x y Λ) := by
  exact finite_cross_scaled a s g hw hr XY.aligned (boxSum_pos a.free r)
    le_rfl hl hu hv h₁ h₂ hs hd ht hh ho

theorem excess_free (μ : ProbabilityMeasure (SpinConfiguration 2)) (g : Ramp.Gap c r J)
    (hl : L.support ⊆ g.left.band) (hu : R.support ⊆ g.right.band)
    (hi : Y.support ⊆ g.middle)
    (l : L.support ⊆ Λ) (u : R.support ⊆ Λ) (v : Y.support ⊆ Λ) (hs : S ⊆ Λ) :
    excess (XY.freeLaw betaChi Λ) (boxSum μ r) L.read (background S Y) R.read =
      info l u (panel Y (boxSum μ r) v) μ r S := by
  have hd : Disjoint Y.support L.support := by
    refine disjoint_left.mpr fun x hx hz => ?_
    exact (mem_sdiff.mp (hi hx)).2 (mem_sdiff.mp (hl hz)).1
  have he : Disjoint Y.support R.support := by
    refine disjoint_left.mpr fun x hx hz => ?_
    exact (mem_sdiff.mp (hu hz)).2 (mem_sdiff.mp (hi hx)).1
  let X := boxSum μ r
  have hf := (Layout.of_panel Y X v).excess_eq (Layout.of_panel L X l) (Layout.of_panel R X u)
    XY.aligned betaChi_pos.le hs (tags_apart hd) (tags_apart he)
    (tags_apart ((g.side.mono_left hl).mono_right hu))
  rw [tags_read,tags_read,labels,tags_read] at hf
  exact hf

theorem pointwise (a : Calibration μ E C ν) (s : Scale E C ν N M m)
    (g : Ramp.Gap c r J) (hw : 1 / g.width ≤ N) (hr : 8*N ≤ r)
    (hl : L.Fits g.left.band M) (hu : R.Fits g.right.band M)
    (hv : Y.Fits U M) (hi : U ⊆ g.middle) (A : Finset Site)
    (hh : 1 ≤ H)
    (ho : ∃ K : Finset (Site × Site), J ∪ A = K.biUnion rect ∧ (K.card : ℝ) ≤ Q) :
    g.cross (Ramp.White.table a.free (boxSum μ r)) L R Y A ≤
      control C E M m r H Q L.support R.support (avoidance μ (J ∪ A)) := by
  rw [cross_excess _ _ _ hl.1 hu.1]
  refine passage a s g hw hr hl hu hv hh ho
    (excess_limit a.free (boxSum μ r) _ _ _) ?_
  filter_upwards [eventually_ge_atTop (J ∪ A)] with Λ hΛ l u v
  exact excess_free μ g hl.1 hu.1 (hv.1.trans hi) l u v hΛ

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge
