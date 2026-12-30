module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cell.Scale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The core grows more rapidly than the outer chart. A second
normalization therefore gives a strictly shrinking annulus, to which
the countable-exception argument applies. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cell

open Set Metric
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {A B E F : Set ℂ} {z : ℂ} {r : ℝ}
    {ι : Type*}

open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open Loop.Time Filter
open Physical (thickness hull core Nested)

variable {G : Ground H} {τ : ℕ → ℝ} {V : Filter Light.Index} {κ s : ℝ}

open UniqueCFT.Entropy.Sweep (PlanarMap magnify)
open UniqueCFT.Geometry.Wedge (Motion conjugate conjugate_commutant conjugate_inv)
open scoped Pointwise

variable {Ω : H}

def factor (κ : ℝ) := 10 - κ
def small (κ : ℝ) := factor κ * (1 - thickness κ)
def large (κ : ℝ) := factor κ * chartRadius κ
def band (κ : ℝ) := ball (0:ℂ) (large κ) \ closure (ball 0 (small κ))

theorem factor_pos (hκ : κ ∈ Ioo (1:ℝ) 2) : 0 < factor κ := by
  unfold factor
  linarith only [hκ.2]

theorem small_pos (hκ : κ ∈ Ioo (1:ℝ) 2) : 0 < small κ :=
  mul_pos (factor_pos hκ) (Physical.core_pos hκ)

theorem small_bound (hκ : κ ∈ Ioo (1:ℝ) 2) : small κ < 10 := by
  have ht := (Physical.gap_one hκ).pos
  have hp := mul_pos (factor_pos hκ) ht
  unfold small factor
  unfold factor at hp
  linarith only [hp,hκ.1]

theorem large_bound (hκ : κ ∈ Ioo (1:ℝ) 2) : 10 < large κ := by
  have ht := mul_lt_mul_of_pos_left (chart_large hκ) (factor_pos hκ)
  unfold large factor
  unfold factor at ht
  linarith only [ht,hκ.2]

theorem small_eq (hκ : κ ∈ Ioo (1:ℝ) 2) : small κ = (10-κ)*κ/(κ+1) := by
  have h : 0 < κ+1 := by linarith only [hκ.1]
  unfold small factor thickness
  field_simp
  ring

theorem small_strict (hs : s ∈ Ioo (1:ℝ) 2) (hκ : κ ∈ Ioo (1:ℝ) 2) (h : s < κ) :
    small s < small κ := by
  rw [small_eq hs,small_eq hκ]
  have ht : s*κ < 2*2 := (mul_lt_mul_of_pos_right hs.2 (zero_lt_one.trans hκ.1)).trans
    (mul_lt_mul_of_pos_left hκ.2 two_pos)
  have hp : 0 < 10 - s - κ - s*κ := by linarith only [hs.2,hκ.2,ht]
  apply (div_lt_div_iff₀ (by linarith only [hs.1]) (by linarith only [hκ.1])).mpr
  linarith only [mul_pos (sub_pos.mpr h) hp]

theorem large_strict (hs : s ∈ Ioo (1:ℝ) 2) (h : s < κ) : large κ < large s := by
  have hp : 0 < 3 + (s+κ)/10 := by linarith only [h,hs.1]
  unfold large factor chartRadius
  linarith only [mul_pos (sub_pos.mpr h) hp]

theorem band_nonempty (hκ : κ ∈ Ioo (1:ℝ) 2) : (band κ).Nonempty := by
  refine ⟨10,?_,?_⟩
  · rw [mem_ball_zero_iff]
    norm_num
    exact large_bound hκ
  intro h
  have he := mem_closedBall_zero_iff.mp (closure_ball_subset_closedBall h)
  norm_num at he
  exact (small_bound hκ).not_ge he

theorem band_strict (hs : s ∈ Ioo (1:ℝ) 2) (hκ : κ ∈ Ioo (1:ℝ) 2) (h : s < κ) :
    closure (band κ) ⊆ band s := by
  have hl : closure (band κ) ⊆ (ball (0:ℂ) (small κ))ᶜ :=
    closure_minimal (fun _ hz hi => hz.2 (subset_closure hi)) isOpen_ball.isClosed_compl
  intro z hz
  exact ⟨closedBall_subset_ball (large_strict hs h)
    (closure_ball_subset_closedBall (closure_mono sdiff_subset hz)),
    fun he => hl hz (closedBall_subset_ball (small_strict hs hκ h) (closure_ball_subset_closedBall he))⟩

theorem countable_core [TopologicalSpace.SeparableSpace H] (q : Lower.Source G τ V)
    (hm : ∀ t : ℝ, 0 < t → PlanarMap G.vacuum (planeNet G.net) (planeNet G.net) (fun z => t • z)) :
    {κ ∈ Ioo (1:ℝ) 2 | ¬ InteriorExact (planeNet G.net) (envelope κ) (core κ)}.Countable := by
  have hc := countable_reverse (D := band) q
    (fun _ _ => isBounded_ball.subset sdiff_subset)
    (fun _ _ => isOpen_ball.sdiff isClosed_closure) (fun _ hκ => band_nonempty hκ)
    (fun _ hs _ hκ => band_strict hs hκ)
  have w : Seamless (planeNet G.net) := ⟨q.planar,q.circles⟩
  refine hc.mono ?_
  rintro κ ⟨hκ,he⟩
  refine ⟨hκ,fun ht => he ?_⟩
  have hp := factor_pos hκ
  refine (interior_scaled hp (hm _ hp) isOpen_ball isBounded_ball isOpen_ball isBounded_ball).mp ?_
  refine (interior_disks hp (Physical.core_pos hκ)).mpr ?_
  exact interior_exact w (disk w 0 (lt_trans (by norm_num) (large_bound hκ))) isOpen_ball
    (disk w 0 (small_pos hκ)) ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cell
