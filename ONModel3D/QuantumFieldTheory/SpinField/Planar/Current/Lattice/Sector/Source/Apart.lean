module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Source.Near
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Block
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Moves
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Functional.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Site

/-!
# The functional on separated tuples

If the functional vanishes on all spin words, the normalized pairings
tend to zero uniformly over all separated tuples in a fixed multiple of
the box. A tuple with the largest value would converge along the
ultrafilter to a word of distinct points.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Source

open Critical NonGaussian MeasureTheory Filter Scaling
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open QFTInfra.LatticeMaximalCorrelation (shift)
open Stress (position)
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Response (mesh mesh_val)
open Functional (Magnetic Separated)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing} {a b k : ℕ}
  {η : ℝ} {r h : ℕ → ℕ} {A : ℕ → ℝ}

/-- One normalized spin word at given sites. -/
def letters (z : Spacing → Spacing) (r : ℕ) (l : Fin k → Fin 2) (x : Fin k → Site) : Observable :=
  ∏ i, shift (x i) (slot z r (.inl (l i)))

theorem letters_eq (z : Spacing → Spacing) (r : ℕ) (l : Fin k → Fin 2) (x : Fin k → Site) :
    letters z r l x = (z (mesh r)).val ^ k • place l x := by
  funext σ
  have he (i : Fin k) : shift (x i) (slot z r (.inl (l i))) σ =
      (z (mesh r)).val * (σ (x i)).val (l i) := by
    change (z (mesh r)).val * (σ (x i + 0)).val (l i) = _
    rw [add_zero]
  rw [letters, Finset.prod_apply, Pi.smul_apply, place_apply, smul_eq_mul]
  simp only [he]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem position_bound {n : ℕ} (hn : 0 < n) {R : ℕ} {x : Site} (hx : x ∈ box (R * n)) :
    ‖position (mesh n) x‖ ≤ R := by
  have h₀ : position (mesh n) 0 = 0 := by
    funext i
    simp [position]
  have hd := ContactGrid.position_distance (mesh n) x 0
  rw [h₀, sub_zero, zero_sub, norm_neg, mesh_val hn] at hd
  have hx' := box_real.mp hx
  rw [hd, inv_mul_le_iff₀ (by exact_mod_cast hn)]
  push_cast at hx'
  linarith

theorem apart_position {δ : ℝ} {n : ℕ} (hn : 0 < n) {l : Fin k → Fin 2} {x : Fin k → Site}
    (hx : x ∈ apart δ n l) : ‖position (mesh n) ∘ x‖ ≤ 6 := by
  refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i => ?_
  have hb := tuples_box (Finset.sdiff_subset hx) i
  rw [show 2 * (3 * n) = 6 * n by ring] at hb
  exact (position_bound hn hb).trans (by norm_num)

theorem apart_distance {δ : ℝ} {n : ℕ} (hn : 0 < n) {l : Fin k → Fin 2} {x : Fin k → Site}
    (hx : x ∈ apart δ n l) {i j : Fin k} (hij : i ≠ j) :
    δ ≤ dist (position (mesh n) (x i)) (position (mesh n) (x j)) := by
  have hs := apart_separated hx hij
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [dist_eq_norm, ContactGrid.position_distance, mesh_val hn, ← dist_eq_norm, dist_comm,
    le_inv_mul_iff₀ hn', mul_comm]
  exact hs

/-- Separated tuples converge along the ultrafilter to distinct points. -/
theorem apart_limit {δ : ℝ} (hδ : 0 < δ) {l : Fin k → Fin 2} {x : ℕ → Fin k → Site}
    (hr : ∀ᶠ j in (hyperfilter ℕ : Filter ℕ), 0 < r j)
    (hx : ∀ᶠ j in (hyperfilter ℕ : Filter ℕ), x j ∈ apart δ (r j) l) :
    ∃ y : Config 2 k, Function.Injective y ∧
      Tendsto (fun j => position (mesh (r j)) ∘ x j) (hyperfilter ℕ) (𝓝 y) := by
  let p (j : ℕ) : Config 2 k := position (mesh (r j)) ∘ x j
  have hp : ∀ᶠ j in (hyperfilter ℕ : Filter ℕ), p j ∈ Metric.closedBall (0 : Config 2 k) 6 := by
    filter_upwards [hx, hr] with j hj hj'
    rw [mem_closedBall_zero_iff]
    exact apart_position hj' hj
  obtain ⟨y, -, hy⟩ := (isCompact_closedBall (0 : Config 2 k) 6).ultrafilter_le_nhds'
    ((hyperfilter ℕ).map p) hp
  have hy' : Tendsto p (hyperfilter ℕ) (𝓝 y) := hy
  refine ⟨y, fun i j hij => ?_, hy'⟩
  by_contra hne
  have hd : Tendsto (fun q => dist (p q i) (p q j)) (hyperfilter ℕ) (𝓝 (dist (y i) (y j))) :=
    (tendsto_pi_nhds.mp hy' i).dist (tendsto_pi_nhds.mp hy' j)
  have hl : δ ≤ dist (y i) (y j) := ge_of_tendsto hd (by
    filter_upwards [hx, hr] with q hq hq'
    exact apart_distance hq' hq hne)
  rw [hij, dist_self] at hl
  exact hδ.not_ge hl

theorem apart_tends (he : Extremal ν a b η r h A) (hm : Moves ν z a b r h)
    (hz : ∀ w, Magnetic w → Separated w → functional ν z a b r h w = 0)
    (l : Fin k → Fin 2) {δ κ : ℝ} (hδ : 0 < δ) (hκ : 0 < κ) :
    ∀ᶠ j in (hyperfilter ℕ : Filter ℕ), ∀ x ∈ apart δ (r j) l,
      |ratio ν a b r h (fun i => letters z (r i) l x) j| ≤ κ := by
  classical
  let P (j : ℕ) (x : Fin k → Site) : Prop := x ∈ apart δ (r j) l ∧
    κ < |ratio ν a b r h (fun i => letters z (r i) l x) j|
  by_contra hn
  have hf : ∀ᶠ j in (hyperfilter ℕ : Filter ℕ), ∃ x, P j x := by
    have h₁ := Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp hn)
    filter_upwards [h₁] with j hj
    push Not at hj
    exact hj
  have hc (j : ℕ) : ∃ x, (∃ y, P j y) → P j x := by
    by_cases hj : ∃ y, P j y
    · exact ⟨hj.choose, fun _ => hj.choose_spec⟩
    · exact ⟨fun _ => 0, fun h => (hj h).elim⟩
  choose x hx' using hc
  have hx : ∀ᶠ j in (hyperfilter ℕ : Filter ℕ), P j (x j) := hf.mono hx'
  have hr : ∀ᶠ j in (hyperfilter ℕ : Filter ℕ), 0 < r j := hyper_le (by
    filter_upwards [eventually_gt_atTop 0] with j hj
    exact hj.trans_le (he.large j))
  obtain ⟨y, hi, hy⟩ := apart_limit hδ hr (hx.mono fun _ hj => hj.1)
  have hw := hm (Sum.inl ∘ l) y hi x hy
  rw [hz _ (Functional.word_magnetic l y) ((Functional.word_separated _ _).mpr hi)] at hw
  have hw' := hw.abs
  rw [abs_zero] at hw'
  have hs := hw'.eventually (gt_mem_nhds hκ)
  obtain ⟨j, hj, hj'⟩ := (hs.and hx).exists
  exact (hj.trans hj'.2).false

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Source
end
