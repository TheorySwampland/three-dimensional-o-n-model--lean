module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Sheet.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Layer.Trial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Draw.Tile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The mean local score of a letter table whose reconstruction is close
to the two tables of a sheet. The subdivision for the two sides is fixed
first and may be any finer one. The number of rows is arbitrary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder

open MeasureTheory Filter StatisticalMechanics Critical NonGaussian
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Recovery.Letter (Sensor)
open Recovery.Letter.Channel (Decoder)
open Recovery.Letter.Window (Near)
open Recovery.Letter.Piece (Index)
open Recovery.Letter.Change (free factor)
open Recovery.Letter.White (signal continuous_signal)
open Recovery.Layer.Band (domain)
open Block (width)
open Equator.Window

variable {H I₁ I₂ : Type}

/-- The amplitudes in one tile, at given heights of its rooms. -/
def rowAmp (X m : ℝ) (h : I₂ → H) (a : I₁ → ℝ) (κ : I₂ → ℝ) (e : H → unitInterval) :
    I₁ ⊕ I₂ → ℝ :=
  Sum.elim (fun i => Real.sqrt (a i / X)) fun j => Real.sqrt (κ j * (m * (1 + (e (h j) : ℝ))) / X)

/-- The signals of one tile. -/
def rowSignal (X m : ℝ) (D₁ : I₁ → Finset Site) (D₂ : I₂ → Finset Site) (h : I₂ → H)
    (a : I₁ → ℝ) (κ : I₂ → ℝ) (e : H → unitInterval) (k : (I₁ ⊕ I₂) × Fin 2) : Observable :=
  signal (Sum.elim D₁ D₂) (rowAmp X m h a κ e) k

theorem rowAmp_measurable {E₀ E₁ : Type} [MeasurableSpace E₀] [MeasurableSpace E₁] (X m : ℝ)
    (h : I₂ → H) {a : E₀ → I₁ → ℝ} (ha : ∀ i, Measurable fun e => a e i) (κ : I₂ → ℝ)
    {g : E₁ → H → unitInterval} (hg : Measurable g) (i : I₁ ⊕ I₂) :
    Measurable fun e : E₀ × E₁ => rowAmp X m h (a e.1) κ (g e.2) i := by
  rcases i with i | j
  · exact (((ha i).comp measurable_fst).div_const X).sqrt
  · have he : Measurable fun e : E₀ × E₁ => (g e.2 (h j) : ℝ) :=
      measurable_subtypeVal.comp ((measurable_pi_apply (h j)).comp (hg.comp measurable_snd))
    exact ((((he.const_add 1).const_mul m).const_mul (κ j)).div_const X).sqrt

theorem rowSignal_joint {E₀ E₁ : Type} [MeasurableSpace E₀] [MeasurableSpace E₁] (X m : ℝ)
    (D₁ : I₁ → Finset Site) (D₂ : I₂ → Finset Site) (h : I₂ → H)
    {a : E₀ → I₁ → ℝ} (ha : ∀ i, Measurable fun e => a e i) (κ : I₂ → ℝ)
    {g : E₁ → H → unitInterval} (hg : Measurable g) (k : (I₁ ⊕ I₂) × Fin 2) :
    Measurable fun p : (E₀ × E₁) × SpinConfiguration 2 =>
      rowSignal X m D₁ D₂ h (a p.1.1) κ (g p.1.2) k p.2 :=
  signal_joint _ (rowAmp_measurable X m h ha κ hg) k

theorem signal_local {I : Type} {C : I → Finset Site} {w : I → ℝ} {c i : Site} {L : ℕ}
    {k : I × Fin 2} (hC : C k.1 ⊆ Block.tile c L i) : Block.Local L (signal C w k) := by
  refine ⟨C k.1,fun σ τ he => ?_,fun x hx y hy => ?_⟩
  · exact congrArg ((Real.sqrt (C k.1).card)⁻¹ * ·)
      (Finset.sum_congr rfl fun x hx => by rw [he x hx])
  · rw [← dist_eq_norm,Block.width]
    push_cast
    exact (dist_triangle_right _ _ _).trans ((add_le_add (Block.tile_dist (hC hx))
      (Block.tile_dist (hC hy))).trans (by linarith))

/-- The rows of all tiles, listed table by table. -/
def rowOrder (I₁ I₂ : Type) : (Near × I₁ ⊕ Near × I₂) ≃ Near × (I₁ ⊕ I₂) :=
  (Equiv.prodSumDistrib Near I₁ I₂).symm

theorem row_joint (X m : ℝ) (D₁ : Near → I₁ → Finset Site) (D₂ : Near → I₂ → Finset Site)
    (h : Near → I₂ → H) (a : Near → I₁ → ℝ) (κ : Near → I₂ → ℝ) (e : Near → H → unitInterval) :
    Draw.joint (rowOrder I₁ I₂) (fun b => rowSignal X m (D₁ b) (D₂ b) (h b) (a b) (κ b)) e =
      signal (Sum.elim (fun i : Near × I₁ => D₁ i.1 i.2) fun j : Near × I₂ => D₂ j.1 j.2)
        (doubleAmp X m (fun j : Near × I₂ => (j.1,h j.1 j.2)) (fun i => a i.1 i.2)
          (fun j => κ j.1 j.2) e) := by
  funext k
  rcases k with ⟨⟨b,i⟩ | ⟨b,j⟩,k⟩
  · rfl
  · rfl

theorem sheet_average {ν : Mesh.Grid.Law} {η B : ℝ} (hν : IsFreeBoundaryState betaChi ν)
    (ht : Current.BoundedTwist) (hη : 0 < η) (hB : 0 < B)
    (hg : ∀ r, Charge.Regular (boxSum ν) (3/2 + η) B r) (hA : Ramp.Shell.Average ν)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ q₀ : ℕ, 0 < q₀ ∧ ∀ K : ℝ, 1 ≤ K → ∀ (H : Type) [Fintype H], ∀ᶠ m : ℝ in atTop,
      ∃ d > (0:ℝ), ∀ᶠ L : ℕ in atTop, ∀ {I₁ I₂ : Type} [Fintype I₁] [Fintype I₂] {q : ℕ}
        {c v : Site} {R : Near → H → Finset Site} {β : Near → H → Index q}
        {D₁ : Near → I₁ → Finset Site} {γ : Near → I₁ → Index q}
        {D₂ : Near → I₂ → Finset Site} {h : Near → I₂ → H} {κ : Near → I₂ → ℝ}
        {E₀ E₁ : Type} [MeasurableSpace E₀] [MeasurableSpace E₁]
        {π₀ : Measure E₀} [IsProbabilityMeasure π₀] {π₁ : Measure E₁} [IsProbabilityMeasure π₁]
        {a : Near → E₀ → I₁ → ℝ} {g : E₁ → H → unitInterval},
        q₀ ≤ q → (∀ e : Near → E₀, Sheet q d K m c L v R β D₁ γ (fun b => a b (e b)) D₂ h κ) →
        (∀ b i, Measurable fun e => a b e i) → MeasurePreserving g π₁ volume →
        ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
          (P : Sensor A c L)
          (D : Near → Decoder A ((E₀ × E₁) × ((I₁ ⊕ I₂) × Fin 2 → ℝ)) ((π₀.prod π₁).prod volume))
          {δ : Near → ℝ} {n : ℕ}, 4 ≤ n → v ∈ domain n →
        (∀ b, Integrable (fun σ => Draw.loss (D b) (P.read σ (v+b.val)) fun e k =>
          rowSignal (boxSum ν (width L)) m (D₁ b) (D₂ b) (h b) (a b e.1) (κ b) (g e.2) k σ)
            (free c L v).toMeasure) →
        (∀ b, (∫ σ, Draw.loss (D b) (P.read σ (v+b.val)) (fun e k =>
          rowSignal (boxSum ν (width L)) m (D₁ b) (D₂ b) (h b) (a b e.1) (κ b) (g e.2) k σ)
            ∂(free c L v).toMeasure) ≤ δ b) →
        (∫ σ, P.average n v σ ∂(free c L v).toMeasure) ≤ ε + factor * ∑ b, δ b := by
  have hp := Block.pinCost_pos
  have hξ : 0 < ε / Block.pinCost := div_pos hε hp
  obtain ⟨n₀,hn₀,htrial⟩ := double_trial hν ht hη hB hg hA hξ
  have hmar : 0 < min (1/10 : ℝ) (Block.Band.margin n₀ / 3) :=
    lt_min (by norm_num) (div_pos (Block.Band.margin_pos _) (by norm_num))
  obtain ⟨q₀,hq₀⟩ := exists_nat_gt (min (1/10 : ℝ) (Block.Band.margin n₀ / 3))⁻¹
  have hq₁ : 0 < q₀ := Nat.cast_pos.mp ((inv_pos.mpr hmar).trans hq₀)
  refine ⟨q₀,hq₁,fun K hK H _ => ?_⟩
  filter_upwards [htrial K hK H] with m hm
  obtain ⟨d,hd,hm⟩ := hm
  refine ⟨d,hd,?_⟩
  filter_upwards [hm] with L hL
  intro I₁ I₂ _ _ q c v R β D₁ γ D₂ h κ E₀ E₁ _ _ π₀ _ π₁ _ a g hq S ha hπ A _ _ _ P D δ n hn hv
    hi hl
  have hq' : 0 < q := hq₁.trans_le hq
  have hs : (q : ℝ)⁻¹ ≤ min (1/10 : ℝ) (Block.Band.margin n₀ / 3) :=
    (inv_le_comm₀ (Nat.cast_pos.mpr hq') hmar).mpr (hq₀.le.trans (Nat.cast_le.mpr hq))
  have hS (e : Near → E₀) :=
    (S e).double (n := n₀) hq' (hs.trans (min_le_left _ _)) (hs.trans (min_le_right _ _))
  let T (b : Near) (e : E₀ × E₁) :=
    rowSignal (boxSum ν (width L)) m (D₁ b) (D₂ b) (h b) (a b e.1) (κ b) (g e.2)
  have hT (b : Near) (k : (I₁ ⊕ I₂) × Fin 2) :
      Measurable fun p : (E₀ × E₁) × SpinConfiguration 2 => T b p.1 k p.2 :=
    rowSignal_joint _ _ _ _ _ (ha b) _ hπ.measurable k
  have hlocal (b : Near) (e : E₀ × E₁) (k : (I₁ ⊕ I₂) × Fin 2) : Block.Local L (T b e k) := by
    refine signal_local (c := c) (i := v+b.val) ?_
    have hr := S fun _ => e.1
    rcases k with ⟨i | j,k⟩
    · exact (hr.first_room b i).trans room_tile
    · exact ((hr.second_room b j).trans (hr.room b _)).trans room_tile
  have h := Draw.tile_average P (rowOrder I₁ I₂) T D hT hlocal hn hv hξ.le (fun J hJ => ?_) hi hl
  · rwa [mul_div_cancel₀ _ hp.ne'] at h
  let F (e : Near → E₀ × E₁) := Block.meanGap c L (Draw.joint (rowOrder I₁ I₂) T e)
    (Draw.joint_measurable (rowOrder I₁ I₂) hT e) v J
  have hF : Gap.Report.Test F 2 := Block.meanGap_test c L v J
    (S := fun e => Draw.joint (rowOrder I₁ I₂) T e) fun k =>
      (hT (rowOrder I₁ I₂ k.1).1 ((rowOrder I₁ I₂ k.1).2,k.2)).comp
        (f := fun p : (Near → E₀ × E₁) × SpinConfiguration 2 => (p.1 (rowOrder I₁ I₂ k.1).1,p.2))
        (((measurable_pi_apply _).comp measurable_fst).prodMk measurable_snd)
  have hs := MeasurePreserving.symm _ (measurePreserving_arrowProdEquivProdArrow E₀ E₁ Near
    (fun _ => π₀) fun _ => π₁)
  have hswap := hs.integral_comp' F
  have hf : Integrable (fun z => F ((MeasurableEquiv.arrowProdEquivProdArrow E₀ E₁ Near).symm z))
      ((Measure.pi fun _ : Near => π₀).prod (Measure.pi fun _ : Near => π₁)) :=
    (hs.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr (hF.integrable _)
  change (∫ e, F e ∂Measure.pi fun _ : Near => π₀.prod π₁) ≤ _
  rw [← hswap,integral_prod _ hf]
  have hb (e₀ : Near → E₀) : (∫ e₁, F ((MeasurableEquiv.arrowProdEquivProdArrow E₀ E₁ Near).symm
      (e₀,e₁)) ∂Measure.pi fun _ : Near => π₁) ≤ ε / Block.pinCost := by
    let w := doubleAmp (boxSum ν (width L)) m (fun j : Near × I₂ => (j.1,h j.1 j.2))
      (fun i : Near × I₁ => a i.1 (e₀ i.1) i.2) fun j => κ j.1 j.2
    let G (e : Near → H → unitInterval) := Block.meanGap c L
      (signal (Sum.elim (fun i : Near × I₁ => D₁ i.1 i.2) fun j : Near × I₂ => D₂ j.1 j.2) (w e))
      (fun u => (continuous_signal _ _ u).measurable) v J
    have hG : Measurable G := (Block.meanGap_test c L v J (S := fun e => signal _ (w e))
      (signal_joint _ (doubleAmp_measurable _ _ _ _ _))).1
    have hp := measurePreserving_pi (fun _ : Near => π₁) (fun _ => volume) fun _ => hπ
    refine Eq.trans_le ?_ (hL (hS e₀) J hJ)
    change _ = ∫ e, G e ∂Measure.pi fun _ : Near => (volume : Measure (H → unitInterval))
    rw [← hp.map_eq,integral_map hp.measurable.aemeasurable hG.aestronglyMeasurable]
    refine integral_congr_ae (.of_forall fun e => ?_)
    have he := row_joint (boxSum ν (width L)) m D₁ D₂ h (fun b => a b (e₀ b)) κ fun b => g (e b)
    have hj : Draw.joint (rowOrder I₁ I₂) T ((MeasurableEquiv.arrowProdEquivProdArrow E₀ E₁ Near).symm
        (e₀,e)) = Draw.joint (rowOrder I₁ I₂)
          (fun b => rowSignal (boxSum ν (width L)) m (D₁ b) (D₂ b) (h b) (a b (e₀ b)) (κ b))
            fun b => g (e b) := rfl
    simp only [F,G,hj,he,w]
  refine (integral_mono_of_nonneg (.of_forall fun e₀ => integral_nonneg fun e₁ => ?_)
    (integrable_const _) (.of_forall hb)).trans_eq (by simp)
  exact integral_nonneg fun _ => tvDist_nonneg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder
end
