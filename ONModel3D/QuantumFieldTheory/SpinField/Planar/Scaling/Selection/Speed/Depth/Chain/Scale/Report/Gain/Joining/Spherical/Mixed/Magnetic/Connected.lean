module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Diameter
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A uniform bound for the global scalar of a connected label.
At small diameter use a chart at one occupied cell. At larger
diameter stop the change of cutoff at a fixed macroscopic radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic

open Finset Filter Network Network.Flow Network.Flow.Mark
open Projection.Registration (Model)
open Pressure.Geometry (contact)
open Atlas (Cell)
open Mixed.Terminal Pocket
open Real (exp)
open scoped Classical Topology

variable {κ : Type} [Fintype κ] {F : Frame κ}

set_option maxHeartbeats 1800000 in
theorem connected {o : F.Tables} (t : Grade.Gain F o) (b : Book κ) (η : Wide)
    (C A Δ : ℝ) (hf : Fit F) (he : F.ends = b.ends) :
    ∃ M > (0:ℝ), ∀ m : Model F,
      itemCost F (width F b) M (base t η) (bound F Δ) (height C η) (mark t η)
        (slope F η) m.loss (stretchBy m (width F b)) ≤ m.cost →
      mark t η ≤ m.mark → η.val * surface (width F b) ≤ m.loss →
      ∀ H : ℝ, ∀ hH : 0 ≤ H, ∃ K ≥ (0:ℝ), ∀ᶠ n : ℕ in atTop,
      ∀ (p : Grade.Sample t b η C A Δ) (I : Finset (Cell n)) (g : Graph),
        (contact n H hH).Connected I → m.Valid Cell.center (1/n) I g →
        |globalAt p m g| ≤ exp (K*I.card)*m.price (1/n) g := by
  obtain ⟨M,hM,h⟩ := registration t b η C A Δ hf he
  refine ⟨M,hM,?_⟩
  intro m hc ha hl H hH
  let a := max m.radius m.guard
  let R := 1/a
  have ha₁ : 1 ≤ a := m.guard_pos.trans (le_max_right ..)
  have ha₀ := zero_lt_one.trans_le ha₁
  have hR : 0 < R := one_div_pos.mpr ha₀
  have hR₁ : R ≤ 1 := (div_le_iff₀ ha₀).mpr (by simpa using ha₁)
  have hm : m.radius*R ≤ 1 := by
    rw [show R = 1/a from rfl,← mul_div_assoc,mul_one,div_le_iff₀ ha₀,one_mul]
    exact le_max_left ..
  have hd : m.guard*R ≤ 1 := by
    rw [show R = 1/a from rfl,← mul_div_assoc,mul_one,div_le_iff₀ ha₀,one_mul]
    exact le_max_right ..
  let fee := farCost (width F b) (height C η) (slope F η)
  let J := max (fee (Atlas.Gap.allowance*(R^3)⁻¹))
    (fee (125*(Atlas.Gap.outerCost*Real.log 4)))
  refine ⟨Diameter.cost m H J,Diameter.cost_nonneg m hH J,?_⟩
  have ht : Tendsto (fun n : ℕ => (1:ℝ) / n) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  filter_upwards [eventually_gt_atTop (0:ℕ),ht.eventually (ge_mem_nhds hR)]
    with n hn hr p I g hI hg
  let s := 1/(n:ℝ)
  let r := Diameter.span m H * I.card * s
  have hs : 0 < s := by unfold s; positivity
  have hsr : s ≤ r := Diameter.scale_le m hI hH hs
  have hz : ∀ i j, (contact n H hH).clash i j → dist i.center j.center ≤ H*s :=
    fun _ _ h' => h'.trans_eq (by rw [show s = 1/(n:ℝ) from rfl,← mul_div_assoc,mul_one])
  have hu : ∀ i : Cell n, ‖i.center‖ = 1 := Cell.center_norm
  have hreg {d : ℝ} (hsd : s ≤ d) (hdR : d ≤ R) :
      m.Valid Cell.center d I g ∧ m.radius*d ≤ 1 := by
    refine ⟨Model.recenter hg fun i hi => ⟨i,hi,?_⟩,
      (mul_le_mul_of_nonneg_left hdR m.radius_pos.le).trans hm⟩
    rw [dist_self,zero_add]
    exact mul_le_mul_of_nonneg_left hsd m.radius_pos.le
  rcases le_total R r with hRr|hrR
  · obtain ⟨hv,hw⟩ := hreg hr le_rfl
    have hv' := (h m hc ha hl p hv hR hw).1 hR₁
    refine hv'.trans ((mul_le_mul_of_nonneg_right (show _ ≤ J from le_max_left _ _) (m.price_pos _ _).le).trans ?_)
    exact Diameter.reprice hI hu hz hg hH hs hr hRr J
  obtain ⟨hv,hw⟩ := hreg hsr hrR
  obtain ⟨w,hw',hcap⟩ := Diameter.cap hI hu hz hg hH hs
  have hgd := (mul_le_mul_of_nonneg_left hrR (zero_le_one.trans m.guard_pos)).trans hd
  have hpos := hs.trans_le hsr
  have hv' := (h m hc ha hl p hv hpos hw).2 w hw' hcap hgd
  have ht' := (hg.2.1.local_readable hcap hw' m.spacing
    (hf.one.trans (band_ge hf)) F.ratio_ge hpos hgd).1
  have he' : globalAt p m g = localAt p w g :=
    Graph.independence p hf hg.2.1 m.spacing hg.2.2.1 hw' ht'
      (fun i => (radius_bound hv i).trans hw)
  rw [he']
  refine hv'.trans ((mul_le_mul_of_nonneg_right (show _ ≤ J from le_max_right _ _) (m.price_pos _ _).le).trans ?_)
  exact Diameter.reprice hI hu hz hg hH hs hsr le_rfl J

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic
end
