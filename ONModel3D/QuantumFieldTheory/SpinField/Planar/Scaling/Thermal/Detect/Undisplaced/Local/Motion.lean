module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Pulse.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Pulse.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Input

/-! Rates and weights of the white panels move with the private heights. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root.Block

open Stress Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Root Stress.Fixed.Construction.Mesh.Root.Block

section

variable {β : ℝ}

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
open Stress.Fixed.Construction.Mesh.Root.Block.Band

variable {N : Nets} {ν : Grid.Law} {ω : Nets.Sample} {b : Bool} {I : Type}
    {A : Finset I} {j : I → Nets.Label} {x : Coefficient} {w : Point 2} {X : ℝ}

theorem native_pos (hν : Row β ν) (N : Nets) (b : Bool) :
    0 < native N ν b := hν.boxSum_pos _

theorem native_le (hν : Row β ν) (hc : N.Comparable) (b d : Bool) :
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
  refine (hν.boxSum_mono hn).trans ?_
  have ht := hν.boxSum_scale hm (show m ≤ 4 * m by omega)
  rw [Nat.cast_mul,Nat.cast_ofNat,div_le_iff₀ (by positivity)] at ht
  refine ht.trans_eq ?_
  change _ = _ * boxSum ν m
  field_simp
  ring

theorem precision_bounds (hν : Row β ν) (hc : N.Comparable)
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

theorem weight_bounds (hν : Row β ν) (hc : N.Comparable)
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

theorem rate_nonneg (hν : Row β ν) (N : Nets) (b : Bool)
    (w : Point 2) (S : Finset Site) (i : Nets.Label) : 0 ≤ pulseRate N ν b w S i :=
  ite_nonneg (div_nonneg (slope_nonneg _ _) (native_pos hν N i.1).le) le_rfl

theorem derivative_nonneg {n : ℕ} (hν : Row β ν)
    (N : Nets) (ω : Nets.Sample) (b : Bool) (j : I → Nets.Label) (A : Finset I)
    (hX : 0 ≤ X) (w : Point 2) (S : Fin n → Finset Site) (z : Site) (i : Fin n) :
    0 ≤ derivative N ν ω b j A X w S z i :=
  mul_nonneg hX (Finset.sum_nonneg fun _ _ => rate_nonneg hν _ _ _ _ _)

end Band

end

section

variable {β : ℝ}

open MeasureTheory ProbabilityTheory QFTInfra.Foundation
open Critical NonGaussian Posterior
open StatisticalMechanics InformationTheory
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open Gap.Report (Test)
open Height.Minimum Height.Distance
open scoped ProbabilityTheory ENNReal

open StatisticalMechanics.PhaseDiagram
open Critical.Interaction hiding radius
open Scaling.Equator.Window

namespace Band
open Stress.Fixed.Construction.Mesh.Root.Block.Band

variable {I : Type} {N : Nets} {ν : Grid.Law} {r L n : ℕ} {ω : Nets.Sample} {b e : Bool}
    {c v z : Site} {j : I → Nets.Label} {A : Finset I} {i : Fin n}

theorem derivative_lower (hν : Row β ν)
    (p : Panel N r ω b j A c L v) (h : Space N b L n)
    {X : ℝ} (hX : 0 ≤ X) (w : Point 2)
    (hz : mid (center c L v) (width L) e i z) :
    z ∈ support N r ω j (rows N ω c L v j A e) ∧
    unitDose N ν b X / maxWeight ≤ derivative N ν ω b j (rows N ω c L v j A e) X w
      (groups N ω b c L v w e) z i := by
  obtain ⟨u,hu,he⟩ := rows_cover p h hz
  have hi : u ∈ owners N ω j (rows N ω c L v j A e) z :=
    mem_owners.mpr ⟨hu,by rw [he]⟩
  refine ⟨mem_support.mpr ⟨p.in_box (mid_ball hz),u,hi⟩,?_⟩
  have hb := native_pos hν N b
  refine (div_le_self (div_nonneg hX hb.le) maxWeight_ge).trans ?_
  unfold derivative
  rw [div_eq_mul_one_div]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (Finset.single_le_sum
    (f := fun q => pulseRate N ν b w (groups N ω b c L v w e i) (j q))
    (fun _ _ => rate_nonneg hν _ _ _ _ _) hi)) hX
  rw [he,pulseRate,ite_eq_left rfl]
  exact div_le_div_of_nonneg_right (groups_lower N ω b w hz) hb.le

theorem motion (hν : Row β ν) (p : Panel N r ω b j A c L v)
    (h : Space N b L n) {X : ℝ} (hX : 0 ≤ X) (w : Point 2)
    {a : Coefficient} (ha : baseRange a) (e : Bool) :
    Ramp.Shell.Motion maxWeight (unitDose N ν b X) (center c L v) (unit e * width L)
      (@start n) (@stop n) (support N r ω j (rows N ω c L v j A e))
      (derivative N ν ω b j (rows N ω c L v j A e) X w (groups N ω b c L v w e))
      (Band.table N ν r ω b j A c L v X w a e) := by
  refine ⟨fun _ _ => rfl,?_,?_,?_,?_,?_⟩
  · intro u hu z _
    have hj : Set.InjOn j (rows N ω c L v j A e : Set I) :=
      p.distinct.mono (fun _ hx => rows_subset hx)
    exact weight_bounds hν p.comparable hj r ω b w
      (shifted_bounded (groups_pairwise h ω c v w e) ha hu) hX z
  · exact fun z _ i => derivative_nonneg hν N ω b j _ hX w _ z i
  · exact fun _ _ _ hz => derivative_zero h ν ω j _ _ w hz
  · exact fun _ _ hz => derivative_lower hν p h hX w hz
  · exact fun u _ i t _ z _ => weight_update N ν r ω b j _ X w _ a u i t z

end Band

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root.Block
end
