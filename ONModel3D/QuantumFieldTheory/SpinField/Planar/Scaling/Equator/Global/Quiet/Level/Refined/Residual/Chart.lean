module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Dyadic.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Piece.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Residual.Price
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The same clearance estimate is used for vectors with a
common preparation bound on one fixed larger disk. The test disk
may shrink, and the larger disk remains fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Residual

open Filter MeasureTheory Real Set Metric
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open Read.Mix (direction norm_direction direction_unit direction_smul)
open Corner.Mix (Admissible reading_unit reading_mono reading_nonneg reading_smul Together)
open Form (Triple Domain conditional information)
open Blend (fee)
open Clearance (beta width width_pos)
open Piece (Row Test Cover)
open scoped Topology ENNReal Pointwise

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {G : Ground H} {x y z v Ω : H}
    {a b s t r q J K C B R : ℝ} {m n : ℕ} {N S T : Set ℂ} {p : ℂ}

def Budget (M : Set ℂ → VonNeumannAlgebra H) (Ω : H) (C : ℝ) : Prop :=
  ∀ m : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ s in 𝓝[>] (0:ℝ),
    ∀ p ∈ ball (0:ℂ) 6, ∀ x, ‖x‖ = 1 → Prepares (M (ball 0 10)) Ω x C →
    Test M x m p s (B*(1+|log s|)^3)

theorem budget (w : Seamless (planeNet G.net)) (hf : Corner.Circles G)
    (h : Read.Dyadic.Regional G) (ht : 0 < t) (hC : 0 ≤ C) :
    Budget (placed (planeNet G.net) t) G.vacuum C := by
  let M := planeNet G.net
  intro m
  have ha : 0 < beta (Clearance.width m) := div_pos (Clearance.width_pos _) (by norm_num)
  obtain ⟨D,hD,hd⟩ := h _ ha (m*2)
  have h₁ := zero_lt_one.trans_le hD
  refine ⟨1500*(D*12^3*(1+18*C)^3),by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (show (0:ℝ) < 1/100 by norm_num))] with s hs hu p hp x hx hX N S T c f g hl hk hi
  change 0 < s at hs
  change s < 1/100 at hu
  have hb : ball c (2*(s/4)) ⊆ ball (0:ℂ) 10 := by
    intro z hz
    exact mem_ball.mpr (by linarith only [mem_ball.mp (hi hz),mem_ball.mp hp,dist_triangle z p 0,hu])
  have h₂ : 1000*beta (Clearance.width m)*(t*(s/4)) ≤ (Read.Dyadic.scale g ht).cross.margin := by
    change 1000*beta (Clearance.width m)*(t*(s/4)) ≤ t*g.cross.margin
    linarith only [mul_le_mul_of_nonneg_left hk ht.le]
  have h₃ : t • ball c (2*(s/4)) ⊆ t • ball (0:ℂ) 10 := image_mono hb
  rw [smul_ball ht.ne',smul_ball ht.ne',Real.norm_of_nonneg ht.le,mul_left_comm t 2] at h₃
  have h₄ : placed M t (ball 0 10) = M (ball (t • (0:ℂ)) (t*10)) := by
    change M (t • ball 0 10) = _
    rw [smul_ball ht.ne',Real.norm_of_nonneg ht.le]
  rw [h₄] at hX
  have e := f.scale ht
  let k := Read.Dyadic.scale g ht
  have hh := hd _ _ _ _ k hl h₂ _ _ e.open_left e.inner e.left isOpen_ball
    (Read.Price.dual_disk w hf _ (by positivity)) h₃
  have hN := Strong.Opening.separate_frame w e.open_base isOpen_ball (Cell.disk w (t • c) k.size)
  have hT : M (t • T) ≤ (M (ball (t • c) (t*(s/4)))).commutant :=
    w.planar.locality (disjoint_compl_left.mono e.outer ball_subset_closedBall)
  have hQ := join_le.mpr ⟨hN,hT.trans (le_join_right _ _)⟩
  let : Nontrivial H := ⟨x,0,norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero)⟩
  have h₅ := hh.charge (Read.slit_prepared hC hX) hx
  refine (chargeAt_le_of_interval hx (w.planar.isotone inter_subset_left) hQ
    (w.planar.locality e.left) hh.apart).trans (h₅.trans (ENNReal.ofReal_le_ofReal ?_))
  rw [log_pow,Nat.cast_ofNat,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 12)]
  have hv := pow_le_pow_left₀ (by positivity)
    (show 1+12*|log s| ≤ 12*(1+|log s|) by linarith) 3
  linarith only [mul_le_mul_of_nonneg_left hv (show 0 ≤ D*(1+18*C)^3 by positivity)]

variable [TopologicalSpace.SeparableSpace H]

theorem whole (w : Seamless M) (h : Budget M Ω C) (n : ℕ) (hR : 12 ≤ R) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ N S T, Dyadic.Small n s R N S T →
    ∀ x, ‖x‖ = 1 → Prepares (M (ball 0 10)) Ω x C →
      chargeAt x (M N) (join (M N) (M T)) (M S) ≤ ENNReal.ofReal (D*(1+|log s|)^3) := by
  obtain ⟨P,hP⟩ := Piece.cover
  obtain ⟨B,hB,hb⟩ := h (n+P.card)
  refine ⟨P.card*B,by positivity,?_⟩
  filter_upwards [Piece.fine (n+P.card) (show 1 ≤ R by linarith only [hR]),hb]
    with s f hv N S T hs x hx hX
  obtain ⟨p,hp,hu⟩ := Piece.containing hs f.1.pos
  obtain ⟨K,g,k⟩ := Piece.row hs hu
  have hi := k.whole w f.1 f.2 g hP (hv p hp x hx hX) (by positivity) hx
  simpa only [Piece.charge,mul_assoc] using hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Residual
