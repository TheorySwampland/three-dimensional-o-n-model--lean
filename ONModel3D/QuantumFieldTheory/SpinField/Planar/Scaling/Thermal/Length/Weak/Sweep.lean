module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Shell
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Crossing.Count

/-! Count separated crossings of a positive-field path before it
reaches the ghost. Centering every translate at a fixed offset from a
crossing leaves an injective map at each layer. Distinct layers use
disjoint sets of centers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open Critical NonGaussian NonGaussian.Bridge Height.Crossing

variable {V E : Type} [Fintype E] [Fintype V] [DecidableEq V]
    {g : Bridge.Graph V E} {p : V → Site} {x : V} {S : Finset V}
    {s r n k : ℕ} {t : ℝ} {w : List (Option V)}

def zone (s r : ℕ) : Finset Site :=
  (box (3*s)).filter (fun z => (3:ℝ)*s ≤ 2*‖z‖ ∧ ‖z‖ + 3*r ≤ 3*s)

private def layer (s r k : ℕ) :=
  band (fun z => 2*(s:ℝ)-‖z‖+r) (k*(4*(r:ℝ))) (4*r) (zone s r)

private theorem window {u : Site} (hr : 1 ≤ r) (hs : 16*r ≤ s) (hk : k*(16*r) ≤ s)
    (hu : ‖u‖ ≤ (↑(2*s - k*(4*r) : ℕ) : ℝ))
    (hl : (↑(2*s - k*(4*r) : ℕ) : ℝ) - 1 < ‖u‖)
    (v : Site) (hv : v ∈ box r) : u-v ∈ layer s r k := by
  have h₀ : k*(4*r) ≤ 2*s :=
    ((Nat.mul_le_mul_left k (show 4*r ≤ 16*r by omega)).trans hk).trans (by omega)
  rw [Nat.cast_sub h₀] at hu hl
  have h₁ : (16:ℝ)*r ≤ s := by exact_mod_cast hs
  have h₂ : (k:ℝ)*(16*r) ≤ s := by exact_mod_cast hk
  have h₃ : (1:ℝ) ≤ r := by exact_mod_cast hr
  have h₄ : 0 ≤ (k:ℝ)*r := by positivity
  have hx := mem_box_norm.mp hv
  have hy := norm_sub_le u v
  have hz := norm_le_norm_sub_add u v
  push_cast at hu hl
  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_box_norm.mpr ?_,?_,?_⟩,?_,?_⟩
  · push_cast
    linarith only [hu,h₁,h₃,h₄,hx,hy]
  · linarith only [hl,h₁,h₂,h₃,hx,hz]
  · linarith only [hu,h₁,h₄,hx,hy]
  · linarith only [hu,hx,hy]
  · linarith only [hl,h₃,hx,hz]

private theorem Local.layer_cover (h : Local g p x S s) (hr : 1 ≤ r) (hs : 16*r ≤ s)
    (hk : k*(16*r) ≤ s) {ht : 0 ≤ t} (hw : ordinary (ghost g S ht) 1 (some x) none w ≠ 0) :
    ∃ f : Site → Site, Set.InjOn f (box r) ∧
      ∀ v ∈ box r, f v ∈ layer s r k ∧ Height.First (target p (f v) r) (· ≠ none) w := by
  have h₀ := (Nat.mul_le_mul_left k (show 4*r ≤ 16*r by omega)).trans hk
  obtain ⟨y,u,w,rfl,hy,hu,hl⟩ :=
    h.cross (d := 2*s - k*(4*r)) (by omega) (by omega) hw
  refine ⟨fun v => p y-v, fun _ _ _ _ he => sub_right_inj.mp he,fun v hv =>
    ⟨window hr hs hk hu hl v hv,prior_of_prefix ?_ hy⟩⟩
  change p y - (p y - v) ∈ box r
  rwa [sub_sub_cancel]

theorem Local.sweep (h : Local g p x S s) (hr : 1 ≤ r) (hs : 16*r ≤ s)
    (hn : n*(16*r) ≤ s) {ht : 0 ≤ t} :
    (n:ℝ) * (((box r).card:ℝ) * Ring.Patch.magnet g x S t) ≤
      ∑ z ∈ zone s r, (reach (ghost g S ht) 1 (some x) none (target p z r)).toReal := by
  let F (z : Site) := (reach (ghost g S ht) 1 (some x) none (target p z r)).toReal
  have hc (k : ℕ) (hk : k ∈ Finset.range n) :
      ((box r).card:ℝ) * Ring.Patch.magnet g x S t ≤ ∑ z ∈ layer s r k, F z := by
    rw [← response_ghost _ _ ht]
    have hk' := (Nat.mul_le_mul_right (16*r) (Finset.mem_range.mp hk).le).trans hn
    exact Weak.cover _ zero_le_one (box r) _ (fun z => target p z r)
      fun _ hw => h.layer_cover hr hs hk' hw
  refine le_trans ?_ (show (∑ k ∈ Finset.range n, ∑ z ∈ layer s r k, F z) ≤ _ from ?_)
  · simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using Finset.sum_le_sum hc
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => ENNReal.toReal_nonneg)
    intro z hz
    obtain ⟨_,_,hm⟩ := Finset.mem_biUnion.mp hz
    exact (Finset.mem_filter.mp hm).1
  · intro i _ j _ hij
    have hd : 0 < 4*(r:ℝ) := by positivity
    rcases lt_or_gt_of_ne hij with h'|h'
    · exact bands_disjoint _ _ hd h'
    · exact (bands_disjoint _ _ hd h').symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak
