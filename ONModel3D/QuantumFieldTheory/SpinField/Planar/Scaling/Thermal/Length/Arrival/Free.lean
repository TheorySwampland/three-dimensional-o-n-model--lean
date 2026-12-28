module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Arrival.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Hit

/-! The first entrance comparison on actual finite free boxes.
The only remaining-graph hypotheses in the relay are a change
of endpoints and a lower bound on ordinary connectivity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Arrival

open Critical NonGaussian.Bridge StatisticalMechanics.PhaseDiagram
open Critical.Drop (axial)
open NonGaussian (betaChi)

variable {β D c K : ℝ} {N i t : ℕ} {z : Site} {a b : ↥(box N)}

def cube (z : Site) (t : ℕ) (x : ↥(box N)) : Prop := x.val - z ∈ box t

/-- The value outside the sampled window is immaterial. -/
def place (N : ℕ) (z x : Site) : ↥(box N) :=
  if h : z + x ∈ box N then ⟨z+x,h⟩ else ⟨0,by simp [mem_box_norm]⟩

theorem place_eq (hs : ∀ x ∈ box t, z+x ∈ box N) (x : Site) (hx : x ∈ box t) :
    (place N z x).val = z+x := by rw [place,dite_eq_left (hs x hx)]

theorem hit_eq (hb : 0 ≤ β) :
    hit hb N t z (a.val,b.val) =
      (visit (freeGraph hb (box N)) 1 a b (cube z t)).toReal := by
  unfold hit
  rw [dite_eq_left ⟨a.property,b.property⟩]
  apply congrArg ENNReal.toReal
  apply congrArg (tested (freeGraph hb (box N)) 1 a b)
  funext w
  unfold mark cube
  split <;> rfl

theorem average_le (hb : 0 ≤ β) (hs : ∀ x ∈ box (3*t), z+x ∈ box N) :
    average (freeGraph hb (box N)) (box (3*t)) (place N z) a b 1 ≤
      splitPair β t z (a.val,b.val) := by
  rw [average,splitPair,div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x hx =>
    Finset.sum_le_sum fun y hy => ?_) (by positivity)
  have h := four_le_free hb a b (place N z x) (place N z y)
  rwa [place_eq hs x hx,place_eq hs y hy] at h

/-- The two ordinary estimates after entering the elevenfold cube.
The graph remains intact inside this cube, with arbitrary depletion
outside it. The entrance site is adjacent to a genuine outside vertex. -/
def Ordinary (hb : 0 ≤ β) (K : ℝ) (N i t : ℕ) (z : Site) (b : ↥(box N)) : Prop :=
  let G := freeGraph hb (box N)
  ∀ j q, Entered G 1 (cube z (11*t)) j q →
    (visit G q j b (cube z t)).toReal * g β i ≤
      K * product G q j b (box (3*t)) (place N z) ∧
    product G q j b (box (3*t)) (place N z) ≤ K * response G q j b * g β i

theorem free_relay (hb : β ∈ Set.Icc (betaChi / 2) betaChi)
    (hd : Density D c) (hc : 0 < c) (hK : 4 * slidingConstant / c ≤ K)
    (hm : (2 : ℝ)^i * m β ≤ D) (hi : 2^i ≤ t)
    (hs : ∀ x ∈ box (3*t), z+x ∈ box N) (ha : ¬ cube z (11*t) a)
    (ho : Ordinary (in_band hb).1.le K N i t z b) :
    hit (in_band hb).1.le N t z (a.val,b.val)^2 * g β i ≤
      2*K^3 * hit (in_band hb).1.le N (11*t) z (a.val,b.val) * splitPair β t z (a.val,b.val) := by
  have hβ := (in_band hb).1
  have hC := slidingConstant_pos
  have hK' : 0 < K := lt_of_lt_of_le (by positivity) hK
  have hg : 0 < g β i := free_axial_pos hβ _
  have hsub (x : ↥(box N)) (hx : cube z t x) : cube z (11*t) x :=
    Cut.box_subset (show t ≤ 11*t by omega) hx
  have hf (x : Site) (hx : x ∈ box (3*t)) : cube z (11*t) (place N z x) := by
    rw [cube,place_eq hs x hx,add_sub_cancel_left]
    exact Cut.box_subset (show 3*t ≤ 11*t by omega) hx
  rw [hit_eq,hit_eq]
  refine le_trans (relay _ zero_le_one ha hsub hf hg hK'.le ?_)
    (mul_le_mul_of_nonneg_left (average_le hβ.le hs) (by positivity))
  intro j q he
  obtain ⟨h₁,h₂⟩ := ho j q he
  refine ⟨h₁,h₂,?_⟩
  have hw : (((2^i : ℕ) : ℝ)) * m β ≤ D := by simpa only [Nat.cast_pow,Nat.cast_two] using hm
  exact (of_density hd hc hb he.decrease (place_eq hs) (one_le_pow₀ one_le_two)
    (show 2^i ≤ 3*t by omega) hw).trans (mul_le_mul_of_nonneg_right hK hg.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Arrival
