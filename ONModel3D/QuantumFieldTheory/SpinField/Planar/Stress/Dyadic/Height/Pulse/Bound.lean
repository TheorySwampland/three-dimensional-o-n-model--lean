module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Pulse.Affine
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Growth

/-! # White-table precision bounds

A site contributes at most one reading per grid. The two native
susceptibilities are comparable even when their radii are rounded
down independently. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Block

open MeasureTheory ProbabilityTheory QFTInfra.Foundation
open Critical NonGaussian Posterior
open StatisticalMechanics InformationTheory
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open Gap.Report (Test)
open Height.Minimum Height.Distance
open scoped ProbabilityTheory ENNReal


open StatisticalMechanics.PhaseDiagram
open Critical.Interaction hiding radius

namespace Band

variable {N : Nets} {ν : Grid.Law} {ω : Nets.Sample} {b : Bool} {I : Type}
    {A : Finset I} {j : I → Nets.Label} {x : Coefficient} {w : Point 2} {X : ℝ}

def limitHeight : ℝ := 2 + (box 5).card * (2 : ℝ)

def cap : ℝ := limitHeight * (16 * slidingConstant)

def maxWeight : ℝ := 1 + 2 * cap

theorem cap_pos : 0 < cap := by
  have := slidingConstant_pos
  unfold cap limitHeight
  positivity

theorem maxWeight_ge : 1 ≤ maxWeight :=
  le_add_of_nonneg_right (mul_nonneg (by norm_num) cap_pos.le)

abbrev native (N : Nets) (ν : Grid.Law) (b : Bool) : ℝ :=
  boxSum ν (2 * ⌊N.length b⌋₊)

abbrev unitDose (N : Nets) (ν : Grid.Law) (b : Bool) (X : ℝ) : ℝ :=
  X / native N ν b

theorem native_pos (hν : IsFreeBoundaryState betaChi ν) (N : Nets) (b : Bool) :
    0 < native N ν b := Threshold.boxSum_pos hν _

theorem native_le (hν : IsFreeBoundaryState betaChi ν) (hc : N.Comparable) (b d : Bool) :
    native N ν b ≤ 16 * slidingConstant * native N ν d := by
  let m := 2 * ⌊N.length d⌋₊
  have hm : 0 < m := by
    have := Nat.le_floor (show ((4:ℕ):ℝ) ≤ N.length d by exact_mod_cast N.length_four d)
    unfold m
    omega
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hn : 2 * ⌊N.length b⌋₊ ≤ 4 * m := by
    suffices h : (⌊N.length b⌋₊:ℝ) ≤ 4 * (⌊N.length d⌋₊:ℝ) by
      have : ⌊N.length b⌋₊ ≤ 4 * ⌊N.length d⌋₊ := by exact_mod_cast h
      unfold m
      omega
    linarith only [hc b d,N.length_four d,Nat.lt_floor_add_one (N.length d),
      Nat.floor_le (N.length_pos b).le]
  refine (Threshold.boxSum_mono hν hn).trans ?_
  have ht := Threshold.boxSum_scale hν hm (show m ≤ 4 * m by omega)
  rw [Nat.cast_mul,Nat.cast_ofNat,div_le_iff₀ (by positivity)] at ht
  refine ht.trans_eq ?_
  change _ = _ * boxSum ν m
  field_simp
  ring

theorem varying_bounds (N : Nets) (ω : Nets.Sample) (b : Bool) (w : Point 2)
    (hx : Height.Minimum.bounded x) (i : Nets.Label) :
    N.varying ω b (profile N w x) i ∈ Set.Icc (1 : ℝ) limitHeight := by
  have hh := Height.level_mem N.k N.D (Nets.side ω i.1).1.2 i.2
  have hu : (N.height ω i) ∈ Set.Icc (1:ℝ) 2 := hh
  unfold Nets.varying
  split
  · have he := observe_mem hx (Height.point N.k N.D i.2 - w)
    exact ⟨he.1,he.2.trans (by unfold limitHeight; linarith)⟩
  exact ⟨hu.1,hu.2.trans (by unfold limitHeight; exact le_add_of_nonneg_right (by positivity))⟩

theorem precision_bounds (hν : IsFreeBoundaryState betaChi ν) (hc : N.Comparable)
    (ω : Nets.Sample) (b : Bool) (w : Point 2) (hx : Height.Minimum.bounded x)
    (i : Nets.Label) :
    precision N ν ω b (profile N w x) i ∈ Set.Icc 0 (cap / native N ν b) := by
  have he := varying_bounds N ω b w hx i
  have hb := native_pos hν N b
  have hd := native_pos hν N i.1
  have hl := native_le hν hc b i.1
  refine ⟨div_nonneg (zero_le_one.trans he.1) hd.le,?_⟩
  change N.varying ω b (profile N w x) i / native N ν i.1 ≤ cap / native N ν b
  rw [div_le_div_iff₀ hd hb]
  refine (mul_le_mul he.2 hl hb.le (by unfold limitHeight; positivity)).trans_eq ?_
  simp only [cap,mul_assoc]

theorem weight_bounds (hν : IsFreeBoundaryState betaChi ν) (hc : N.Comparable)
    (hj : Set.InjOn j (A : Set I)) (r : ℕ) (ω : Nets.Sample) (b : Bool)
    (w : Point 2) (hx : Height.Minimum.bounded x) (hX : 0 ≤ X) (z : Site) :
    (whitePanel N ν r ω b j A X (profile N w x)).weight z ∈
      Set.Icc 0 (maxWeight * unitDose N ν b X) := by
  have hu := precision_bounds hν hc ω b w hx
  have hb := (native_pos hν N b).le
  have he : ((owners N ω j A z).card:ℝ) ≤ 2 := by exact_mod_cast owners_card hj N ω z
  refine ⟨mul_nonneg hX (Finset.sum_nonneg fun i _ => (hu (j i)).1),?_⟩
  calc
    _ ≤ X * ∑ _i ∈ owners N ω j A z, cap / native N ν b :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => (hu (j i)).2) hX
    _ ≤ X * (2 * (cap / native N ν b)) := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he
        (div_nonneg cap_pos.le hb)) hX
    _ = 2 * cap * unitDose N ν b X := by unfold unitDose; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
      (div_nonneg hX hb)

theorem rate_nonneg (hν : IsFreeBoundaryState betaChi ν) (N : Nets) (b : Bool)
    (w : Point 2) (S : Finset Site) (i : Nets.Label) : 0 ≤ pulseRate N ν b w S i :=
  ite_nonneg (div_nonneg (slope_nonneg _ _) (native_pos hν N i.1).le) le_rfl

theorem derivative_nonneg {n : ℕ} (hν : IsFreeBoundaryState betaChi ν)
    (N : Nets) (ω : Nets.Sample) (b : Bool) (j : I → Nets.Label) (A : Finset I)
    (hX : 0 ≤ X) (w : Point 2) (S : Fin n → Finset Site) (z : Site) (i : Fin n) :
    0 ≤ derivative N ν ω b j A X w S z i :=
  mul_nonneg hX (Finset.sum_nonneg fun _ _ => rate_nonneg hν _ _ _ _ _)

end Band

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Block
end
