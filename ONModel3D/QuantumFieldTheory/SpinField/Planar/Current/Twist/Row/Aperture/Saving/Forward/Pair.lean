module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Forward.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Forward.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Window.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Label.Square.Local

/-! The same finite-volume pair is used for the unmarked reverse
term, the ordinary forward exchange, and the loss at an inner hit.
Both remote labels may occupy a single site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Forward

open NonGaussian Bridge Bridge.Arm
open NonGaussian.Threshold (axial axial_pos betaChi_pos free_at_chi)
open NonGaussian.Qualification (amplitude amplitude_pos)
open StatisticalMechanics.PhaseDiagram Scaling.Record
open Scaling.Record.Axis (volumeWeight)
open scoped ENNReal

local notation "ν" => XY.freeState betaChi
local notation "G" N => freeGraph betaChi_pos.le (box N)

variable {N j d : ℕ} {p A C : ℝ}

theorem read_plain (x y u v : Cell N) :
    read (G N) 1 (pair (x,y)) (pair (u,v)) =
      ENNReal.ofReal (kernel (G N) 1 (plain (x,y) u v)) := by
  rw [read,Sector.residual_one,tips_charge,tips_charge,kernel,Graph.weaken_one]
  rfl

theorem plain_four (x y u v : Cell N) :
    kernel (G N) 1 (plain (x,y) u v) =
      fourPoint (XY.freeLaw betaChi (box N)) x.val y.val u.val v.val := by
  rw [kernel,Graph.weaken_one]
  exact freeGraph_fourPoint _ _ x y u v

theorem plain_le (x y u v : Cell N) :
    kernel (G N) 1 (plain (x,y) u v) ≤ fourPoint ν x.val y.val u.val v.val := by
  rw [kernel,Graph.weaken_one]
  refine (Occupation.full free_at_chi _).trans_eq ?_
  simp only [plain,tips,map_div,map_mul,relabel_evaluation]
  rfl

def PairBound (j d : ℕ) (C : ℝ) : Prop :=
  ∀ x u v : Site, (2:ℝ)^(j-d) ≤ dist u x → (2:ℝ)^(j-d) ≤ dist v x →
    fourPoint ν x x u v ≤ C * amplitude ν (2^j) * axial ν (2^j)

theorem PairBound.plain (h : PairBound j d C) {x u v : Cell N}
    (hu : (2:ℝ)^(j-d) ≤ dist u.val x.val) (hv : (2:ℝ)^(j-d) ≤ dist v.val x.val) :
    kernel (G N) 1 (Forward.plain (x,x) u v) ≤ C * amplitude ν (2^j) * axial ν (2^j) :=
  (plain_le x x u v).trans (h _ _ _ hu hv)

theorem PairBound.read (h : PairBound j d C) {x : Cell N} {u : Cell N × Cell N}
    (hu : (2:ℝ)^(j-d) ≤ dist u.1.val x.val) (hv : (2:ℝ)^(j-d) ≤ dist u.2.val x.val) :
    Saving.read (G N) 1 (pair (x,x)) (pair u) ≤
      ENNReal.ofReal (C * amplitude ν (2^j) * axial ν (2^j)) := by
  rw [read_plain]
  exact ENNReal.ofReal_le_ofReal (h.plain hu hv)

theorem PairBound.insertion (h : PairBound j d C) (x a b : Cell N)
    (ha : (2:ℝ)^(j-d) ≤ dist a.val x.val) (hb : (2:ℝ)^(j-d) ≤ dist b.val x.val) :
    Contact.insertion N (a.val,b.val) x.val ≤ C * amplitude ν (2^j) * axial ν (2^j) := by
  rw [Contact.insertion,ite_eq_left (show a.val ∈ box N ∧ b.val ∈ box N ∧ x.val ∈ box N from
    ⟨a.property,b.property,x.property⟩),fourPoint_swap,← plain_four x x a b]
  exact (half_le_self (nonneg ..)).trans (h.plain ha hb)

theorem pair_bound (hp : 3/2 < p) (hA : 0 < A)
    (hg : ∀ R, Charge.Regular (boxSum ν) p A R)
    (hw : ∃ C > (0:ℝ), ∀ i j : ℕ, i ≤ j → volumeWeight ν i ≤ C * volumeWeight ν j)
    (d : ℕ) : ∃ C > (0:ℝ), ∀ j ≥ d+2, PairBound j d C := by
  obtain ⟨D,hD,hd⟩ := previous hw d
  obtain ⟨F,hF,hf⟩ := Window.past hp hA hg d
  have hpF := zero_lt_one.trans_le hF
  refine ⟨8*D*F,by positivity,fun j hj x u v hu hv => ?_⟩
  have h := Scaling.Thermal.Length.Return.Label.local_upper Window.active
    (r := 2^(j-d)) (u := u) (v := v) (x := x)
    (by simpa only [Dipole.Label.Far,Nat.cast_pow,Nat.cast_two] using hu)
    (by simpa only [Dipole.Label.Far,Nat.cast_pow,Nat.cast_two] using hv)
  have ha := amplitude_pos free_at_chi (2^j)
  exact h.trans ((mul_le_mul (mul_le_mul_of_nonneg_left (hd j hj) (by norm_num : (0:ℝ) ≤ 8))
    (hf j (by omega)) (axial_pos free_at_chi _).le (by positivity)).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Forward
end
