module

public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.LocalCharge
public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.Six
public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.Supremum
import Mathlib.Tactic.Ring

/-! Fix the three layer spacings and one common buffer first. The
remaining wall cost tends to zero at area scale, uniformly in the
exterior laws. See os/vector/surface.md, lines 3–10 and 54–64. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface

open Filter
open scoped Topology

open MeasureTheory LayerChain

variable {N : ℕ+} {β : ℝ} {r : Fin 3 → ℕ} {b L w : ℕ}
    {μ ν : ProbabilityMeasure (SpinConfiguration N)}

/-- The buffer can be fixed after the accuracy is prescribed. -/
def Subarea (N : ℕ+) (β : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ w : ℕ, ∀ᶠ L in atTop,
    ∀ μ ν : ProbabilityMeasure (SpinConfiguration N),
      InRegion β (box (L+w)) μ → InRegion β (box (L+w)) ν →
        Lateral.entropy β (box L) μ ν ≤ ε * (L:ℝ)^2

theorem subarea_of_charge (hβ : 0 ≤ β) (h : ∀ k, SmallCharge N hβ k) :
    Subarea N β := by
  intro ε he
  let δ := ε / 108
  have hd : 0 < δ := by unfold δ; positivity
  choose r u hu using fun k => h k δ hd
  let b := (Finset.univ.sup r) + 2
  let w := Finset.univ.sup u
  have hb (k) : r k + 2 ≤ b :=
    Nat.add_le_add_right (Finset.le_sup (f := r) (Finset.mem_univ k)) 2
  have hw (k) : u k ≤ w := Finset.le_sup (f := u) (Finset.mem_univ k)
  have ht := (tendsto_sub_atTop_nat b).eventually (eventually_all.mpr hu)
  refine ⟨b+w,?_⟩
  filter_upwards [ht, (tendsto_overhead β b r).eventually_lt_const (half_pos he),
    eventually_ge_atTop b, eventually_gt_atTop 0] with L hcharge hcost hL hpos μ ν hμ hν
  rw [← Nat.add_assoc L b w] at hμ hν
  have hp (i : Side) : (panel L b r i).charge hβ μ ν ≤ δ * ((panel L b r i).base.card : ℝ) := by
    rw [Panel.charge, charge_offset]
    exact hcharge i.1 _ _ ((buffered_panel hb i hμ).mono le_rfl (hw i.1))
      ((buffered_panel hb i hν).mono le_rfl (hw i.1))
  have hc := (div_lt_iff₀ (sq_pos_of_pos (Nat.cast_pos (α := ℝ) |>.mpr hpos))).mp hcost
  refine (six_le hβ hb hL hμ hν hd.le hp).trans ((add_le_add hc.le le_rfl).trans_eq ?_)
  unfold δ
  ring

theorem Subarea.gibbs (hs : Subarea N β) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ L in atTop, ∀ μ ν : ProbabilityMeasure (SpinConfiguration N),
      IsGibbsState β μ → IsGibbsState β ν →
        Lateral.entropy β (box L) μ ν ≤ ε * (L:ℝ)^2 := by
  obtain ⟨w,hw⟩ := hs ε he
  filter_upwards [hw] with L hL μ ν hμ hν
  exact hL μ ν (inRegion_of_gibbs hμ _) (inRegion_of_gibbs hν _)

theorem Subarea.tendsto {u v : ℕ → ProbabilityMeasure (SpinConfiguration N)} {w : ℕ → ℕ}
    (hs : Subarea N β) (hw : Tendsto w atTop atTop)
    (hu : ∀ᶠ L in atTop, InRegion β (box (L+w L)) (u L))
    (hv : ∀ᶠ L in atTop, InRegion β (box (L+w L)) (v L)) :
    Tendsto (fun L => Lateral.entropy β (box L) (u L) (v L) / (L:ℝ)^2) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨d,hd⟩ := hs (ε/2) (half_pos he)
  filter_upwards [hu, hv, hd, hw.eventually (eventually_ge_atTop d), eventually_gt_atTop 0]
    with L hμ hν hl hdL hL
  have h₀ := box_mono (Nat.le_add_right L (w L))
  have h₁ := box_mono (Nat.add_le_add_left hdL L)
  have hn := Lateral.entropy_nonneg (hμ _ h₀).window (hν _ h₀).window
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg hn (sq_nonneg _))]
  exact lt_of_le_of_lt ((div_le_iff₀ (by positivity)).mpr
    (hl _ _ (hμ.mono h₁) (hν.mono h₁))) (half_lt_self he)

theorem Subarea.tendsto_gibbs (hs : Subarea N β)
    (hμ : IsGibbsState β μ) (hν : IsGibbsState β ν) :
    Tendsto (fun L => Lateral.entropy β (box L) μ ν / (L:ℝ)^2) atTop (𝓝 0) :=
  hs.tendsto (u := fun _ => μ) (v := fun _ => ν) tendsto_id
    (Eventually.of_forall fun _ => inRegion_of_gibbs hμ _)
    (Eventually.of_forall fun _ => inRegion_of_gibbs hν _)

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface
end
