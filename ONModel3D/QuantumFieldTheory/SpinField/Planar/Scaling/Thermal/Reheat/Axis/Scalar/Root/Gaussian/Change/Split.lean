module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Change.Link
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Mirror.Assembly

/-! The change between two adjacent nets splits into a part without
displacement and a displaced part, both with the common support. Its
prediction on every outer wall has a bound without a gain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Design

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Root

variable {d : Design} {v : ℕ → ℝ} {u p : ℕ} {N : Nets}

theorem reach_le (d : Design) (hv : 0 < v p) (hv' : v p ≤ 1) :
    Grid.Net.reach (p * v p) (Mesh.depth d.A (v p)) ≤ reportRadius v 204 d.A p := by
  have h₁ := zero_le_one.trans (Mesh.depth_one d.hA hv hv')
  exact Nat.ceil_mono (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num : (102:ℝ) ≤ 204)
      (mul_nonneg (Nat.cast_nonneg _) hv.le)) h₁)

/-- Both readings on the cube of the common support. -/
theorem scalar_support (d : Design) (ha : Adjacent v u p) (b : Length.Band) (c : Part) :
    (Continuous (d.scalar b p (v p) c) ∧
      DependsOn (d.scalar b p (v p) c) (box (reportRadius v 204 d.A p) : Set Site)) ∧
    (Continuous (d.scalar b u (v u) c) ∧
      DependsOn (d.scalar b u (v u) c) (box (2*reportRadius v 204 d.A p) : Set Site)) := by
  have h₁ := ha.fine
  have h₂ := ha.fine.trans_le ha.decrease
  have h₃ := ha.decrease.trans ha.coarse
  have hp := ha.positive.trans_le ha.le
  have hx := d.scalar_local b hp h₁ h₃ c
  have hy := d.scalar_local b ha.positive h₂ ha.coarse c
  refine ⟨⟨hx.1,hx.2.mono (Finset.coe_subset.mpr (Cut.box_subset (d.reach_le h₁ h₃)))⟩,
    hy.1,hy.2.mono (Finset.coe_subset.mpr (Cut.box_subset ?_))⟩
  exact (d.reach_le h₂ ha.coarse).trans (ha.radius_le d.hA (by norm_num : (0:ℝ) ≤ 204))

theorem Link.displaced (hp : d.Link v u p N) (b : Length.Band) (c : Part) :
    let V := d.increment N b c
    let S := shiftSum (2*N.reach) V - total (2*N.reach) V
    let T := d.turnover N b v u p c + total (2*N.reach) V
    d.scalar b p (v p) c - d.scalar b u (v u) c = T + S ∧
      Continuous S ∧ DependsOn S (box (2*(2*N.reach)) : Set Site) ∧
      Continuous T ∧ DependsOn T (box (2*(2*N.reach)) : Set Site) := by
  intro V S T
  have he : d.scalar b p (v p) c - d.scalar b u (v u) c = T + S := by
    rw [hp.split b c]
    unfold T S
    abel
  have hV (x) := hp.local_increment b c x
  have hcS : Continuous S := by
    have h₁ : Continuous (shiftSum (2*N.reach) V) := by
      rw [show shiftSum (2*N.reach) V = fun σ => ∑ x ∈ box (2*N.reach),
        V x (QFTInfra.Lattice.MaximalCorrelation.translate x σ) by
          funext σ
          rw [shiftSum,Finset.sum_apply]]
      exact continuous_finsetSum _ fun x _ => (hV x).1.comp
        (continuous_pi fun _ => continuous_apply _)
    have h₂ : Continuous (total (2*N.reach) V) := by
      rw [show total (2*N.reach) V = fun σ => ∑ x ∈ box (2*N.reach), V x σ by
        funext σ
        rw [total,Finset.sum_apply]]
      exact continuous_finsetSum _ fun x _ => (hV x).1
    exact h₁.sub h₂
  have hdS : DependsOn S (box (2*(2*N.reach)) : Set Site) := by
    intro σ τ hs
    simp only [S,Pi.sub_apply,shiftSum,total,Finset.sum_apply]
    refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun y hy => (hV y).2.1 fun x hx => ?_)
      (Finset.sum_congr rfl fun y _ => (hV y).2.1 fun x hx => hs x
        (Finset.mem_coe.mpr (Cut.box_subset (by omega) hx)))
    refine hs _ (Finset.mem_coe.mpr ?_)
    have h := Displacement.add_mem (Finset.mem_coe.mp hx) hy
    rw [show 2*N.reach + 2*N.reach = 2*(2*N.reach) by omega,add_comm x y] at h
    exact h
  obtain ⟨hr₁,hr₀⟩ := d.scalar_support hp.scales.adjacent b c
  have hx := hp.scales.reach_eq
  have hT : T = (d.scalar b p (v p) c - d.scalar b u (v u) c) - S := by rw [he]; abel
  have hcT : Continuous T := by rw [hT]; exact (hr₁.1.sub hr₀.1).sub hcS
  refine ⟨he,hcS,hdS,hcT,?_⟩
  rw [hT]
  intro σ τ hs
  refine congrArg₂ (· - ·) (congrArg₂ (· - ·) (hr₁.2 fun x hx' => hs x ?_)
    (hr₀.2 fun x hx' => hs x ?_)) (hdS hs)
  · exact Finset.mem_coe.mpr (Cut.box_subset (by omega) (Finset.mem_coe.mp hx'))
  · exact Finset.mem_coe.mpr (Cut.box_subset (by omega) (Finset.mem_coe.mp hx'))

theorem scalar_prediction (d : Design) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ (b : Length.Band) (v : ℕ → ℝ) (u p n : ℕ) (c : Part), Adjacent v u p →
      4 ≤ Mesh.length v u → 4 ≤ Mesh.length v p → d.breadth v p ≤ n →
      Volume.prediction b (d.scalar b p (v p) c - d.scalar b u (v u) c) n ≤
        P * ((Mesh.length v p)⁻¹ ^ 3 * Mesh.depth d.A (v p)^24) := by
  let W := Grid.Window.standard d.k d.hk
  let P₀ := |price W d.k 1|
  refine ⟨9*P₀,by positivity,?_⟩
  intro b v u p n c ha h₀ h₁ hn
  have hs : 0 < Mesh.length v p := by linarith
  have hs₀ : 0 < Mesh.length v u := by linarith
  have hd₁ := Mesh.depth_one d.hA ha.fine (ha.decrease.trans ha.coarse)
  have hd₀ := Mesh.depth_one d.hA (ha.fine.trans_le ha.decrease) ha.coarse
  have h₂ := d.reach_le ha.fine (ha.decrease.trans ha.coarse)
  have h₃ := (d.reach_le (ha.fine.trans_le ha.decrease) ha.coarse).trans
    (ha.radius_le d.hA (by norm_num : (0:ℝ) ≤ 204))
  have hr : 1 ≤ reportRadius v 204 d.A p := Nat.ceil_pos.mpr
    (mul_pos (mul_pos (by norm_num) hs) (zero_lt_one.trans_le hd₁))
  rw [breadth] at hn
  have hn₁ : 1 ≤ n := by omega
  obtain ⟨hr₁,hr₀⟩ := d.scalar_support ha b c
  have hb₁ := Volume.scalar_lp W b (Grid.heights d.k d.height) d.hk h₁ hd₁
    (le_refl 1) (Cut.box_subset (show Grid.Net.reach (Mesh.length v p) (Mesh.depth d.A (v p)) ≤ 4*n
      from h₂.trans (by omega))) c
  have hb₀ := Volume.scalar_lp W b (Grid.heights d.k d.height) d.hk h₀ hd₀
    (le_refl 1) (Cut.box_subset (show Grid.Net.reach (Mesh.length v u) (Mesh.depth d.A (v u)) ≤ 4*n
      from h₃.trans (by omega))) c
  have hp₁ := (Volume.prediction_le_norm b hn₁ le_rfl hr₁.1).trans hb₁
  have hp₀ := (Volume.prediction_le_norm b hn₁ le_rfl hr₀.1).trans hb₀
  have hi : (Mesh.length v u)⁻¹ ≤ 2 * (Mesh.length v p)⁻¹ := by
    rw [← one_div,← div_eq_mul_inv,div_le_div_iff₀ hs₀ hs]
    linarith only [ha.length_right]
  have htr := ha.depth_le d.hA
  have ht₀ := zero_le_one.trans hd₀
  let L := (Mesh.length v p)⁻¹ ^ 3 * Mesh.depth d.A (v p)^24
  have hu₁ : Volume.prediction b (d.scalar b p (v p) c) n ≤ P₀ * L := by
    refine hp₁.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_abs_self _)
      (mul_nonneg (by positivity) (pow_nonneg (ht₀.trans htr) _))
  have hu₀ : Volume.prediction b (d.scalar b u (v u) c) n ≤ P₀ * (8*L) := by
    refine hp₀.trans ?_
    rw [mul_assoc]
    refine mul_le_mul (le_abs_self _) ?_ (by positivity) (abs_nonneg _)
    refine (mul_le_mul (pow_le_pow_left₀ (by positivity) hi 3)
      (pow_le_pow_left₀ ht₀ htr 24) (by positivity) (by positivity)).trans_eq ?_
    unfold L
    ring
  exact (Volume.prediction_sub_le b n hr₁.1 hr₀.1).trans
    ((add_le_add hu₁ hu₀).trans_eq (by unfold L; ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Design
end
