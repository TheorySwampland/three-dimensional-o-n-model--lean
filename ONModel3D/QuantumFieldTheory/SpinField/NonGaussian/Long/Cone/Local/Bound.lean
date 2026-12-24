module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Local.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Cell

/-! The reading with two marks at arrival states is asymptotically at most the double integral of the crossed mark of the scaling limit, for all windows of the marks. Close cells are negligible, and separated cells are compared with large free boxes and distant legs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Local

open MeasureTheory Filter Set QFTInfra.Foundation Threshold Relative Bridge Bridge.Prediction
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain
open Bridge.Chain.Local (World Leg Spread Far limitField double Forked nears pairs pairs_le cut_far tent_continuous tent_nonneg field_n_measurable)
open NearLeg (width)
open Harmonic (Limit.Joint)
open Qualification (amplitude amplitude_pos)
open Height.Wave (Space)
open State
open scoped Topology ENNReal
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {η α p ρ ρ₁ R t C₁ : ℝ} {M : ℕ} {v : ℕ → ℕ} {𝒰 : Ultrafilter ℕ}
  {S : ℕ → Arrival} {κ f φ ψ B : Space → ℝ}


/-- In free boxes which obey the demand r every local window is a start with calm and bounded ways. -/
def Easy (hν : IsFreeBoundaryState betaChi ν) (v : ℕ → ℕ) (𝒰 : Filter ℕ) (r : Demand) : Prop :=
  ∀ (Λ : ℕ → Finset Site) (o : ∀ i, ↥(Λ i)), (∀ i, r (v i) 0 (Λ i)) → ∀ ρ κ, Window κ ρ →
    Start 𝒰 (media hν v (fun i => full (crate (Λ i) (o i))) fun _ => full_nonneg _) ρ
      fun i => (media hν v (fun i => full (crate (Λ i) (o i))) (fun _ => full_nonneg _) i).spot κ

theorem read_marks (N : Medium) (σ : N.I → ℝ≥0∞) {φ φ' ψ ψ' : Space → ℝ} (h : ∀ x, φ x ≤ φ' x) (h' : ∀ x, ψ x ≤ ψ' x) (f : Space → ℝ) :
    N.read σ [φ,ψ] f ≤ N.read σ [φ',ψ'] f := by
  have hv := N.volume_pos
  have ht := N.time_pos
  have m {φ φ' : Space → ℝ} (h : ∀ x, φ x ≤ φ' x) : N.mark φ ≤ N.mark φ' := fun x =>
    ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (h _) (by positivity))
  exact mass_under _ N.nonneg (.cons (m h) (.cons (m h') .nil))

theorem cell_trade (G B κ φ : Space → ℝ) (j : ℕ) (z : Site) : trade G B κ (cell j φ z) = cell j (trade G B κ φ) z := by
  funext x
  simp only [trade,cell]
  ring

/-- Two marks in close cells carry little time between all local windows, once the cells are small. -/
def Sparse (𝒰 : Filter ℕ) (N : ℕ → Medium) (ρ₁ ρ : ℝ) : Prop :=
  ∀ κ f φ, Window κ ρ → Window f ρ → Window φ ρ₁ → ∀ L : ℕ, ρ ≤ L → ∀ ε : ℝ≥0∞, ε ≠ 0 → ∃ j₀ : ℕ, ∀ j ≥ j₀, ∀ᶠ i in 𝒰,
    ∑ z ∈ nears L j, (N i).read ((N i).spot κ) [cell j φ z.1,cell j φ z.2] f ≤ ε

theorem sparse_state (hj : Limit.Joint ν η atTop v) (hη : 0 ≤ η) (h𝒰 : (𝒰:Filter ℕ) ≤ atTop) (hp : 0 ≤ p) (hp' : p < 3) (hM : 16 ≤ M)
    (hS : ∀ i, (S i).Ready M (v i)) (hpr : ∀ i, Pristine ν (S i).q ((S i).panel (v i))) (hC₁ : 0 ≤ C₁)
    (hw : ∀ᶠ i in (𝒰:Filter ℕ), width ν p (v i) ≤ C₁*amplitude ν (2^(v i))) (hρ : ρ₁ < ρ) (hρ' : ρ < 16)
    (SM : ∀ κ, Window κ ρ → Start 𝒰 (media hj.free v S fun i => (hS i).intact.nonneg) ρ
      fun i => (media hj.free v S (fun i => (hS i).intact.nonneg) i).spot κ) :
    Sparse 𝒰 (media hj.free v S fun i => (hS i).intact.nonneg) ρ₁ ρ := fun κ _ _ hκ hf hφ _ hL _ hε =>
  close_cells hj hη h𝒰 hp hp' hM hS hpr hC₁ hw hκ hf hφ hρ hρ' (hρ.le.trans hL) (SM κ hκ) hε

/-- The bound for all windows of two marks. -/
theorem pair_upper (hj : Limit.Joint ν η atTop v) (hη : 0 < η) (hη' : η < 1/8) (h𝒰 : (𝒰:Filter ℕ) ≤ atTop) (W : World ν η 𝒰 v) (hα : 0 ≤ α)
    (hT : Forked ν 𝒰 v α) {r : Demand} (hr : r.Ample) (hE : Easy hj.free v 𝒰 r)
    (hwd : ∀ i, (S i).Wide (Faithful ν) (v i)) (hq : ∀ i, 0 ≤ (S i).q) (hQ : ∀ i, (S i).q ≤ 1) (hsp : Sparse 𝒰 (media hj.free v S hq) ρ₁ ρ)
    (FM : Flat 𝒰 (media hj.free v S hq) (clean (green ν v)) α ρ)
    (SM : ∀ κ, Window κ ρ → Start 𝒰 (media hj.free v S hq) ρ
      fun i => (media hj.free v S hq i).spot κ)
    (hκ : Window κ ρ) (hf : Window f ρ) (hφ : Window φ ρ₁) (hψ : Window ψ ρ₁) (hρ : ρ₁ < ρ) (ht : ρ₁ < t)
    (hB : Base B R) (hBt : Leg t (flatten B)) (hR : ρ ≤ R) :
    Below 𝒰 (fun i => (media hj.free v S hq i).read ((media hj.free v S hq i).spot κ) [φ,ψ] f)
      fun _ => double (flatten (trade (clean (green ν v)) B κ φ)) (flatten (trade (clean (green ν v)) B f ψ))
        ((limitField ν 𝒰 v t).n (flatten B) (flatten B)) := by
  classical
  have hν := hj.free
  let G := clean (green ν v)
  have hG : Regular G := regular hj hη hη'
  let N := media hν v S hq
  let H := (limitField ν 𝒰 v t).n (flatten B) (flatten B)
  have hH : Measurable fun p : Point 2 × Point 2 => H p.1 p.2 := field_n_measurable W hBt hBt
  let φ' := trade G B κ φ
  let ψ' := trade G B f ψ
  have trade_win {g h : Space → ℝ} (hg : Window g ρ₁) (hh : Window h ρ) : Window (trade G B h g) ρ₁ :=
    Order.Window.mul hg ((hG.pot_continuous hh.continuous (Order.Window.compact hh)).div (hG.pot_continuous hB.window.continuous
      (Order.Window.compact hB.window)) fun x => (hB.pot_pos hG x).ne') fun x => div_nonneg (hG.pot_nonneg hh.nonneg x) (hB.pot_pos hG x).le
  have hφ' : Window φ' ρ₁ := trade_win hφ hκ
  have hψ' : Window ψ' ρ₁ := trade_win hψ hf
  refine .of_forall fun ε hε _ => ?_
  obtain ⟨L,hL'⟩ := exists_nat_ge ρ
  have hL : ρ₁ ≤ L := hρ.le.trans hL'
  let χ (x : Space) : ℝ := φ x+ψ x
  have hχ : Window χ ρ₁ := ⟨hφ.continuous.add hψ.continuous,fun x => add_nonneg (hφ.nonneg x) (hψ.nonneg x),
    fun x hx => by simp only [χ,hφ.outside x hx,hψ.outside x hx,add_zero]⟩
  obtain ⟨j,hclose⟩ := hsp κ f χ hκ hf hχ L hL' ε hε
  have hclose := hclose j le_rfl
  let A := pairs L j
  have hA {z : Site × Site} (hz : z ∈ A) : ¬Local.Close z.1 z.2 := (Finset.mem_filter.mp hz).2
  -- one large free box at every scale for all separated pairs of cells
  have lim (z : Site × Site) (hz : z ∈ A) := far_limit (δ := 1/2^j) W (cell_window hφ' j z.1) (cell_window hψ' j z.2)
    (cut_far (hA hz)) hB.window.nonneg hB.window.nonneg hBt hBt ht (by positivity)
  choose! Λ₀ hΛ₀ using lim
  let Λ₁ (i : ℕ) : Finset Site := A.biUnion fun z => Λ₀ z i
  have hbox (i : ℕ) : ∃ Λ : Finset Site, Faithful ν (v i) 0 Λ ∧ r (v i) 0 Λ ∧ Λ₁ i ⊆ Λ ∧ (0:Site) ∈ Λ :=
    ((faithful_ample hν (v i) 0).and ((hr (v i) 0).and ((eventually_ge_atTop (Λ₁ i)).and (eventually_ge_atTop {(0:Site)})))).exists.imp
      fun Λ h => ⟨h.1,h.2.1,h.2.2.1,Finset.singleton_subset_iff.mp h.2.2.2⟩
  choose Λ q₁ q₂ q₃ q₄ using hbox
  let o (i : ℕ) : ↥(Λ i) := ⟨0,q₄ i⟩
  let T (i : ℕ) : Arrival := crate (Λ i) (o i)
  have hTw (i : ℕ) : (T i).Wide (Faithful ν) (v i) := q₁ i
  let K := media hν v (fun i => full (T i)) fun i => full_nonneg (T i)
  have FN (R : ℝ) : Flat 𝒰 K G α R := flat_full (S := T) hj hη hη' h𝒰 W hT hTw R
  have SN (R : ℝ) (κ : Space → ℝ) (h : Window κ R) := hE Λ o q₂ R κ h
  have hcell (z : Site × Site) (hz : z ∈ A) : Below 𝒰 (fun i => (N i).read ((N i).spot κ) [cell j φ z.1,cell j ψ z.2] f)
      fun _ => double (flatten (cell j φ' z.1)) (flatten (cell j ψ' z.2)) H := by
    have t₁ := separated_below (S := S) (T := T) hj h𝒰 W hα hG hwd hTw hq hQ FM (FN ρ)
      SM (SN ρ) hκ hf (cell_window hφ j z.1) (cell_window hψ j z.2) hρ (show (0:ℝ) < 1/2^j by positivity) fun x y hx hy => by
        have h := Local.apart_dist (hA hz) (X := x.ofLp) (Y := y.ofLp) (right_ne_zero_of_mul hx) (right_ne_zero_of_mul hy)
        rw [dist_eq_norm] at h
        exact h.trans (flat_le (x-y))
    have w {g : Space → ℝ} (hg : Window g ρ₁) : Window g R := Order.Window.mono hg (hρ.le.trans hR)
    have t₂ := (change_legs (FN R) hG hα (SN R) (Order.Window.mono hκ hR) (Order.Window.mono hf hR) hB hB
      (w (cell_window hφ j z.1)) (w (cell_window hψ j z.2))).1
    rw [cell_trade,cell_trade] at t₂
    have hl := hΛ₀ z hz Λ o (.of_forall fun i => (Finset.subset_biUnion_of_mem (fun z => Λ₀ z i) hz).trans (q₃ i))
    have hfin : double (flatten (cell j φ' z.1)) (flatten (cell j ψ' z.2)) H ≠ ⊤ := by
      have := double_cross (δ := 1/2^j) W (flatten_spread (cell_window hφ' j z.1)) (flatten_spread (cell_window hψ' j z.2)) (cut_far (hA hz)) hBt hBt ht (by positivity)
      simp only [H]
      rw [this]
      exact ENNReal.ofReal_ne_top
    exact t₁.trans (t₂.trans (.of_tendsto hl tendsto_const_nhds hfin hfin le_rfl))
  have hsplit (i : ℕ) : (N i).read ((N i).spot κ) [φ,ψ] f = ∑ z ∈ nears L j, (N i).read ((N i).spot κ) [cell j φ z.1,cell j ψ z.2] f+
      ∑ z ∈ A, (N i).read ((N i).spot κ) [cell j φ z.1,cell j ψ z.2] f := by
    rw [read_cells (N i) (box (L*2^j)) (fun z x => (cell_window hφ j z).nonneg x) (fun z x => (cell_window hψ j z).nonneg x)
      (cell_sum hφ hL j) (cell_sum hψ hL j),← Finset.sum_product' (f := fun z z' => (N i).read ((N i).spot κ) [cell j φ z,cell j ψ z'] f)]
    exact (Finset.sum_filter_add_sum_filter_not _ (fun p : Site × Site => Local.Close p.1 p.2) _).symm
  have hnear : ∀ᶠ i in (𝒰:Filter ℕ), ∑ z ∈ nears L j, (N i).read ((N i).spot κ) [cell j φ z.1,cell j ψ z.2] f ≤ ε := by
    filter_upwards [hclose] with i hi
    refine (Finset.sum_le_sum fun z _ => read_marks (N i) _ (fun x => ?_) (fun x => ?_) f).trans hi
    · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (hψ.nonneg x)) tent_nonneg
    · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (hφ.nonneg x)) tent_nonneg
  have hfar := Below.sum A hcell
  have hparts : ∑ z ∈ A, double (flatten (cell j φ' z.1)) (flatten (cell j ψ' z.2)) H ≤ double (flatten φ') (flatten ψ') H :=
    double_parts A hH (fun z => flatten_continuous (cell_window hφ' j z.1)) (fun z => flatten_continuous (cell_window hψ' j z.2))
      (fun z X => (cell_window hφ' j z.1).nonneg _) (fun z X => (cell_window hψ' j z.2).nonneg _)
      (fun X Y => pairs_le (flatten_spread hφ') (flatten_spread hψ') hL A (Finset.filter_subset _ _)) fun X => hφ'.nonneg _
  intro ε' hε'
  filter_upwards [hnear,hfar ε' hε'] with i i₁ i₂
  change (N i).read ((N i).spot κ) [φ,ψ] f ≤ _
  rw [hsplit]
  refine (add_le_add i₁ (i₂.trans (add_le_add_left hparts _))).trans_eq ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Local
end
