module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Table.Turn
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Each short addition in the physical table is the corrected
conditional information of its two actual arcs minus the second
difference of the relative entropy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Table

open Filter MeasureTheory Real Set
open Loop (patch latitude Weight)
open UniqueCFT.Geometry (angleWidth angleWidth_pos)
open scoped Topology

variable {a b c h θ r κ : ℝ} {n k l : ℕ}

open Metric
open Corner.Shape (radius radius_pos radius_strict)
open Latitude (widths belt)
open Physical (core hull thickness)
open UniqueCFT.Entropy.Sweep (magnify)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Modular.Inclusion (Ground)
open scoped Pointwise

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {x : H} {ξ : ℝ → H} {T : ℝ} {z : ℝ × ℝ}

open Corner (Rotations Polar rotateSphere)
open Corner.Shape (reading_fixed)
open Latitude (tubeCost)
open Physical (arc)
open UniqueCFT.Entropy.Sweep.ArcLoop (overlap_union rotated)
local notation "R" => Corner.Mix.reading

open Physical (first last increment)

def entry (f : ℝ → ℝ) (n k : ℕ) : ℝ :=
  2*f ((k+1:ℝ)*Loop.arc n) - f (k*Loop.arc n) - f ((k+2:ℝ)*Loop.arc n)

def pole (a b : ℝ) (f : ℝ → ℝ) : ℝ :=
  a+b-2*(f (12*angleWidth)-f (4*angleWidth))

def ends (a b : ℝ) (f : ℝ → ℝ) (h : ℝ) : ℝ :=
  a+b+(-(2*π)/h)*(f (2*h)-f h)

theorem partial_sum (f : ℝ → ℝ) (hl : l ∈ Finset.Ioc (4*n) (12*n)) :
    prefixCost (entry f n) (l-2) =
      (f (2*Loop.arc n)-f (Loop.arc n)) -
        (f (l*Loop.arc n)-f ((l-1:ℕ)*Loop.arc n)) := by
  let F (j : ℕ) := f (j*Loop.arc n)
  let g (j : ℕ) := F (j+1) - F (j+2)
  obtain ⟨hlo,hhi⟩ := Finset.mem_Ioc.mp hl
  have he : ∀ k ∈ Finset.Ioc 0 (l-2), entry f n k = g k - g (k-1) := by
    intro k hk
    have hk' := (Finset.mem_Ioc.mp hk).1
    dsimp only [entry,g,F]
    rw [show k-1+1 = k by omega,show k-1+2 = k+1 by omega]
    push_cast
    ring
  rw [prefixCost,Finset.sum_congr rfl he,Loop.Lattice.telescope g 0 _ (Nat.zero_le _)]
  dsimp only [g,F]
  rw [show l-2+1 = l-1 by omega,show l-2+2 = l by omega]
  norm_num
  ring

theorem cancel (a b : ℝ) (f : ℝ → ℝ) (hn : 0 < n) :
    Quiet.reading (pole a b f) (entry f n) n = ends a b f (Loop.arc n) := by
  let F (j : ℕ) := f (j*Loop.arc n)
  have hl (k : ℕ) : F (k*n) = f (k*angleWidth) := by
    rw [show F (k*n) = f (((k*n:ℕ):ℝ)*Loop.arc n) from rfl,
      Nat.cast_mul,mul_assoc,Loop.Lattice.width hn]
  have he : ∑ l ∈ Finset.Ioc (4*n) (12*n), prefixCost (entry f n) (l-2) =
      (8*(n:ℝ))*(f (2*Loop.arc n)-f (Loop.arc n)) - (F (12*n) - F (4*n)) := by
    rw [Finset.sum_congr rfl (fun l h => partial_sum f h),Finset.sum_sub_distrib,
      Loop.Lattice.telescope F _ _ (by omega),Finset.sum_const,Nat.card_Ioc,
      show 12*n-4*n=8*n by omega,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
  have hd : -(2*π)/Loop.arc n = -(16*n) := by
    have hh : 0 < (n:ℝ) := by exact_mod_cast hn
    unfold Loop.arc
    field_simp
    ring
  rw [Quiet.reading,he,hl,hl,pole,ends,hd]
  norm_num
  ring

theorem linear (J L : ℝ) (K M : ℕ → ℝ) (n : ℕ) :
    Quiet.reading (J-L) (fun k => K k-M k) n =
      Quiet.reading J K n - Quiet.reading L M n := by
  simp only [Quiet.reading,prefixCost,Finset.sum_sub_distrib]
  ring

theorem congr (J L : ℝ) (K M : ℕ → ℝ) (n : ℕ) (hj : J = L)
    (hk : ∀ k : ℕ, 0 < k → k+2 ≤ 12*n → K k = M k) :
    Quiet.reading J K n = Quiet.reading L M n := by
  rw [hj,Quiet.reading,Quiet.reading]
  refine congrArg (fun t => L-2*t) (Finset.sum_congr rfl fun l hl => Finset.sum_congr rfl fun k h => ?_)
  obtain ⟨h₁,h₂⟩ := Finset.mem_Ioc.mp h
  have := (Finset.mem_Ioc.mp hl).2
  exact hk k h₁ (by omega)

theorem corrected {J L U : ℝ} {K M W : ℕ → ℝ} {f : ℝ → ℝ}
    (hn : 0 < n) (hj : U = J-L+pole a b f)
    (hk : ∀ k, 0 < k → k+2 ≤ 12*n → W k = K k-M k+entry f n k) :
    Quiet.reading U W n =
      Quiet.reading J K n - Quiet.reading L M n + ends a b f (Loop.arc n) := by
  have he := congr (U-pole a b f) (J-L) (fun k => W k-entry f n k) (fun k => K k-M k) n
    (by rw [hj,add_sub_cancel_right]) (fun k h₁ h₂ => by rw [hk k h₁ h₂,add_sub_cancel_right])
  rw [linear,linear,cancel a b f hn] at he
  exact sub_eq_iff_eq_add.mp he

def slotEnergy (G : Ground H) (x : H) (z : ℝ × ℝ) (n k : ℕ) : ℝ :=
  Form.corner (net G z) (Physical.first n k (Loop.Ratio.radius z)) (Physical.last n k (Loop.Ratio.radius z))
    x G.vacuum

theorem slot_expansion (hg : Rotations G ξ) (hx : ‖ξ T‖ = 1)
    (hz : z ∈ patch) (hn : 0 < n) (hk : k+2 ≤ 12*n) :
    slotEnergy G (ξ T) z n k =
      increment (ξ T) (net G z) n k (Loop.Ratio.radius z) -
      increment G.vacuum (net G z) n k (Loop.Ratio.radius z) + entry (arcCost G (ξ T) z) n k := by
  let h := Loop.arc n
  let b := π/2-k*h/2
  let c := π/2+k*h/2
  let κ := Loop.Ratio.radius z
  have hh : 0 < h := Loop.Lattice.angle_pos hn
  have hl : b ≤ c := by
    dsimp only [b,c]
    linarith only [mul_nonneg (Nat.cast_nonneg k) hh.le]
  have hm : c+h-(b-h) ≤ π + π/2 := by
    unfold b c h
    linarith only [Quiet.total hn hk]
  have hi : Physical.first n k κ ∩ Physical.last n k κ = arc b c κ :=
    (Physical.gap_one (ratio_mem hz)).inter (sub_le_self _ hh.le) hl (le_add_of_nonneg_right hh.le) hm
  have hu : Physical.first n k κ ∪ Physical.last n k κ = arc (b-h) (c+h) κ :=
    overlap_union _ _ (sub_le_self _ hh.le) hl (le_add_of_nonneg_right hh.le)
  rw [slotEnergy,Form.corner,hx,one_pow,one_mul,Read.Mix.direction_unit hx]
  change (info (ξ T) _ _ _).toReal - (info G.vacuum _ _ _).toReal +
    R (net G z (Physical.first n k κ)) _ _ + R (net G z (Physical.last n k κ)) _ _ -
    R (net G z (Physical.first n k κ ∩ Physical.last n k κ)) _ _ -
    R (net G z (Physical.first n k κ ∪ Physical.last n k κ)) _ _ = _
  rw [hi,hu]
  have hh₁ : R (net G z (Physical.first n k κ)) (ξ T) G.vacuum =
      arcCost G (ξ T) z ((k+1:ℝ)*h) :=
    (cost hg hz T (b-h) c).trans (congrArg _ (by unfold b c; ring))
  have hh₂ : R (net G z (Physical.last n k κ)) (ξ T) G.vacuum =
      arcCost G (ξ T) z ((k+1:ℝ)*h) :=
    (cost hg hz T b (c+h)).trans (congrArg _ (by unfold b c; ring))
  have hh₃ : R (net G z (arc b c κ)) (ξ T) G.vacuum =
      arcCost G (ξ T) z (k*h) :=
    (cost hg hz T b c).trans (congrArg _ (by unfold b c; ring))
  have hh₄ : R (net G z (arc (b-h) (c+h) κ)) (ξ T) G.vacuum =
      arcCost G (ξ T) z ((k+2:ℝ)*h) :=
    (cost hg hz T (b-h) (c+h)).trans (congrArg _ (by unfold b c; ring))
  rw [hh₁,hh₂,hh₃,hh₄,entry]
  unfold info increment h
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Table
