module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Edge.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Edge.Network
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Tactic.Positivity

/-! Transfer the uniform vacuum estimate to a clipped pair in an arbitrary scaled chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Edge

open Metric Set Corner.Thin Bow.Fan

variable {c p q x y : ℂ} {X Y : Set ℂ} {ρ C h : ℝ}

open Bow.Fan (direction)

open Filter Corner
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.Sweep (magnify)
open scoped Pointwise ENNReal Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {s : ℝ} {P Q Z : Set ℂ}

theorem place_fare (N : Network G) (hs : 0 < s)
    (hP : IsOpen P) (hQ : IsOpen Q) (hZ : IsOpen Z) :
    fare G (magnify s P) (magnify s Q) (magnify s Z) = fare G P Q Z := by
  have he (A : Set ℂ) : shift 1 s 0 ⁻¹' magnify s A = A := by
    have hi : Function.Injective (fun x : ℂ => s • x) := smul_right_injective _ hs.ne'
    rw [show shift 1 s 0 = (fun x : ℂ => s • x) by funext; simp [shift]]
    exact preimage_image_eq _ hi
  have ho {A : Set ℂ} (ha : IsOpen A) : IsOpen (magnify s A) := ha.smul₀ hs.ne'
  rw [N.move 1 hs 0 (ho hP) (ho hQ) (ho hZ),he,he,he]

theorem chart (d : Rim C h c p q ρ X Y) (hh : 0 < h)
    (hd : Changes (ball c ρ) (lobe c p q ρ C h ∩ side c p q)
      (lobe c p q ρ C h \ side c p q) P Q Z) :
    Changes (ball 0 1) (first (point c ρ p) (point c ρ q) C 1 h)
      (second (point c ρ p) (point c ρ q) C h)
      (shift 1 ρ c ⁻¹' P) (shift 1 ρ c ⁻¹' Q) (shift 1 ρ c ⁻¹' Z) := by
  have hρ : 0 < ρ := lt_of_lt_of_le (by norm_num) d.size.1
  have he (z : ℂ) : point c ρ (shift 1 ρ c z) = z := by
    rw [point,shift,add_sub_cancel_right,inv_smul_smul₀ hρ.ne']
    simp

  have hm : shift 1 ρ c ⁻¹' ball c ρ = ball 0 1 := by
    ext z
    rw [mem_preimage,mem_ball,mem_ball_zero_iff]
    conv_rhs => rw [← he z,point_norm hρ,inv_mul_lt_iff₀ hρ,mul_one]
  have hc := shift_continuous 1 ρ c
  have hx := Corner.Chart.pull _ hd (hd.first.preimage hc)
    (hd.second.preimage hc) (hd.test.preimage hc)
  rw [hm] at hx
  refine hx.enlarge ?_ ?_
  · exact fun z hz => (he z) ▸ point_first d hh hz
  exact fun z hz => (he z) ▸ (point_second d hh hz).1

def Paid (G : Ground H) (C h : ℝ) :=
  ∀ p q : ℂ, p ∈ sphere 0 1 → q ∈ sphere 0 1 → p ≠ q →
    ∀ P Q Z, Changes (ball 0 1) (first p q C 1 h) (second p q C h) P Q Z →
      fare G P Q Z ≤ ENNReal.ofReal (h ^ ((5:ℝ)/4))

theorem clipped (N : Network G) (hw : Paid G C h) (hh : 0 < h) (hs : 0 < s)
    (d : Rim C h c p q ρ X Y) {a b : ℝ} (ha : h ≤ a) (hb : h ≤ b)
    (hX : IsOpen X) (hY : IsOpen Y) :
    let U := clip (ball c ρ) p q a b X
    let V := clip (ball c ρ) p q a b Y
    fare G (magnify s (U ∩ V)) (magnify s U) (magnify s (V \ closure U)) ≤
      ENNReal.ofReal (h ^ ((5:ℝ)/4)) := by
  have ht := trimmed ha hb d hX hY
  have hρ : 0 < ρ := lt_of_lt_of_le (by norm_num) d.size.1
  dsimp only
  rw [place_fare N hs ht.first ht.second ht.test,N.move 1 hρ c ht.first ht.second ht.test]
  refine hw _ _ ?_ ?_ (point_ne hρ d.proper) _ _ _ (chart d hh ht)
  · rw [mem_sphere,dist_zero_right]
    exact (point_end hρ d.start).1
  rw [mem_sphere,dist_zero_right]
  exact (point_end hρ d.finish).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Edge
end
