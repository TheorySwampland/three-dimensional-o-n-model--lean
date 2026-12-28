module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Forward.Wide
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Forward.Source

/-! Use one of the actual negative labels as the distant endpoint
of the auxiliary dipole. Its other endpoint lies on the axis at
twice the splitting radius. This works at repeated negative labels
and for coincident roots. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Forward

open Filter NonGaussian Bridge StatisticalMechanics.PhaseDiagram Scaling.Record
open NonGaussian.Threshold (axial axial_pos betaChi_pos free_at_chi)
open NonGaussian.Qualification (amplitude amplitude_pos)
open Scaling.Record.Axis (volumeWeight)
open scoped ENNReal Classical

local notation "ν" => XY.freeState betaChi
local notation "G" N => freeGraph betaChi_pos.le (box N)

variable {N j i k q B : ℕ} {x a b : Cell N} {p A K C M ε : ℝ}
variable {V : Contact.Annulus} {y : Cell N} {d : ℝ}

theorem displacement (h : Floor V j N d) (hk : 1 ≤ k) (hj : k ≤ j)
    (hx : x.val ∈ Contact.region V j) :
    ∃ a : Cell N, a.val ∈ patch V j ∧ dist a.val x.val = 2*(2:ℝ)^(j-k) := by
  let z : Site := x.val + Pi.single 0 (↑(2*2^(j-k):ℕ) : ℤ)
  have hz : dist z x.val = 2*(2:ℝ)^(j-k) := by
    rw [show z = x.val + Pi.single 0 (↑(2*2^(j-k):ℕ) : ℤ) from rfl,
      dist_self_add_left,Threshold.Step.axis_norm,Nat.cast_mul,Nat.cast_pow,Nat.cast_two]
  have hp : z ∈ patch V j := by
    apply patch_shift hx
    rw [hz,← pow_succ']
    exact pow_le_pow_right₀ one_le_two (by omega)
  exact ⟨⟨z,h.inside hp⟩,hp,hz⟩

theorem root {r : Cell N} {T : List (Cell N)} (h : Floor V j N d) (hd : 0 < d)
    (hp : PairBound j V.L C) (hs : SplitBound j k (V.a/4) (V.A+V.a/2+1) ε)
    (hr : r.val ∈ Contact.region V j) (hc : dist r.val x.val ≤ (2:ℝ)^(j-k))
    (ha : dist a.val x.val = 2*(2:ℝ)^(j-k))
    (hw : ∀ z ∈ b::T, Wide V j x y z)
    (ht : ∀ z ∈ b::T, 9*(2:ℝ)^(j-V.L) ≤ dist z.val r.val) :
    Root (G N) r a b T (d * axial ν (2^j)) (C * amplitude ν (2^j) * axial ν (2^j))
      (ε * axial ν (2^j)^2) := by
  have h₀ := show 0 < (2:ℝ)^(j-k) by positivity
  have hf (z) (hz : z ∈ b::T) : (2:ℝ)^(j-V.L) ≤ dist z.val r.val := by
    linarith only [ht z hz,show 0 < (2:ℝ)^(j-V.L) by positivity]
  refine ⟨h.lower hd (patch_center hr) (patch_box V (hw b List.mem_cons_self).inside),
    fun _ hi _ hj => hp.plain (hf _ hi) (hf _ hj),fun i hi z hz => ?_⟩
  exact (hw i hi).split (hw z hz) hs (by linarith only [hc,h₀]) (by linarith only [ha,h₀])

private theorem normalize {g d C : ℝ} (hg : 0 < g) (hd : 0 < d) (hC : 0 < C) (b ε : ℝ) :
    20 * (C*b*g * (3 * (C*b*g * (ε*d^2/(60*C^2) * g^2)) / (d*g))) / (d*g) =
      ε * b^2 * g^2 := by
  field_simp
  ring

theorem point (hm : 20 ≤ V.a * 2^V.L) (h₁ : 1 ≤ k) (hk : V.L ≤ k)
    (hq : k ≤ q) (hj : k ≤ j) (hd : 0 < d) (hC : 0 < C)
    (hr : Source V j k q N d) (hp : PairBound j V.L C)
    (hs : SplitBound j k (V.a/4) (V.A+V.a/2+1) (ε*d^2/(60*C^2)))
    (hx : x.val ∈ Contact.region V j) (hy : y.val ∈ Contact.region V j)
    (hc : dist y.val x.val ≤ (2:ℝ)^(j-q))
    {U W : Cell N × Cell N} (hu : U ∈ Saving.ends V N j x.val) (hw : W ∈ Saving.ends V N j y.val) :
    forward (G N) (ball x.val ((2:ℝ)^(j-q))) x y U W ≤
      ENNReal.ofReal (ε * amplitude ν (2^j)^2 * axial ν (2^j)^2) := by
  obtain ⟨a,ha,he⟩ := displacement hr.full h₁ hj hx
  have hq' : (2:ℝ)^(j-q) ≤ 2^(j-k) :=
    pow_le_pow_right₀ one_le_two (Nat.sub_le_sub_left hq j)
  have hc' := hc.trans hq'
  have hc'' := hc'.trans (pow_le_pow_right₀ one_le_two (Nat.sub_le_sub_left hk j))
  have hall (z) (hz : z ∈ ends U W) := wide hm (hk.trans hj) hu hw hc'' hz
  let b := U.1
  have hb : Wide V j x y b := hall b List.mem_cons_self
  have ht (z) (hz : z ∈ b::ends U W) : Wide V j x y z := by
    rcases List.mem_cons.mp hz with rfl|hz
    · exact hb
    exact hall z hz
  have hL := root (r := x) hr.full hd hp hs hx (by rw [dist_self]; positivity)
    he ht (fun z hz => (ht z hz).left)
  have hR := root hr.full hd hp hs hy hc' he ht (fun z hz => (ht z hz).right)
  have hout : ¬ ball x.val ((2:ℝ)^(j-q)) a := by
    exact not_lt.mpr (by linarith only [hq',he,show 0 < (2:ℝ)^(j-k) by positivity])
  have hg := axial_pos free_at_chi (2^j)
  have hbg := hr.residual x a b hx ha (patch_box V hb.inside) he.ge (hb.far hk)
  refine (ordinary (G N) _ x y (fun z hz => (hall z hz).out hk hq) hout
    (hb.out hk hq) (mul_pos hd hg) (mul_pos hd hg) hbg hL hR).trans_eq ?_
  exact congrArg ENNReal.ofReal (normalize hg hd hC _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Forward
end
