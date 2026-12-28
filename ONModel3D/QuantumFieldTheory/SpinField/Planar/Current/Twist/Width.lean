module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Absorb
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Tile

/-! First take infinite time on the same tiled section, then take its
width to infinity through multiples of the free square width. The
normalization uses the area of the free square exactly. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist

open StatisticalMechanics NonGaussian Threshold
open MeasureTheory Filter LeeYang FixedCenter.Large
open Susceptibility.Ray (axes)
open Susceptibility.Pressure (sectionLog)
open Charge (cycle layerKernel plane level sectionPotential tendsto_log_cycle)
open scoped Topology

theorem potential_eq (B : Finset Site) (s : Pattern 2 B) :
    potential B s = betaChi * Cylinder.lateral (graph B).left (graph B).right s := by
  simp only [potential, ContinuousMap.coe_mk, Twist.action, Stiffness.Slab.act, projection,
    Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, LayerBridge.Capacity.exchange,
    Cylinder.lateral, Finset.mul_sum]
  rfl

theorem vertical_eq (B : Finset Site) (μ : ℝ) (s t : Pattern 2 B) :
    Cylinder.vertical 0 1 μ s t =
      ∑ x, (plane axes).turn.link (μ : ℂ) (s x).val (t x).val := by
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Charge.plane_link, Cylinder.edge, contact, wedge]
  push_cast
  ring

namespace Tile

theorem free_cycle (B : Finset Site) (μ : ℝ) (m : ℕ) :
    Cylinder.twisted (N := 2) 0 1 (Cylinder.first (graph B).left (m+1))
      (Cylinder.second (graph B).right (m+1)) (fun _ => betaChi) (Cylinder.longitudinal μ) =
    cycle (prior ↥B 2) (link B μ) m := by
  have he := Susceptibility.Section.cycle_eq_integral betaChi_pos.le
    (plane axes).turn μ (potential B) m
  rw [Cylinder.twisted]
  refine Eq.trans ?_ (Complex.ofReal_re _)
  rw [link, he]
  refine congrArg Complex.re (integral_congr_ae (.of_forall fun σ => ?_))
  dsimp only
  rw [Charge.ring_layer, Cylinder.total_closed]
  refine congrArg Complex.exp (Finset.sum_congr rfl fun k _ => ?_)
  rw [potential_eq, vertical_eq, add_comm]

theorem free_limit (R : ℕ) (μ : ℝ) :
    Tendsto (fun m : ℕ => value (Cylinder.first (graph (base R)).left (m+1))
        (Cylinder.second (graph (base R)).right (m+1)) (fun _ => betaChi)
        (Cylinder.longitudinal μ) / (m + 2 : ℝ)) atTop (𝓝 (sectionGain R μ)) := by
  have ht (t : ℝ) := tendsto_log_cycle betaChi_pos.le
    (fun _ => (plane axes).turn) (fun _ => t) (potential (base R))
  refine ((ht μ).sub (ht 0)).congr fun m => ?_
  rw [value, free_cycle, ← sub_div]
  have hz {α γ : Type} : (0 : α ⊕ γ → ℝ) = Cylinder.longitudinal 0 := by
    funext x
    cases x <;> rfl
  rw [hz, free_cycle]
  rfl

variable {M : ℕ} [NeZero M]

theorem periodic_cycle (μ : ℝ) (m : ℕ) :
    value Prod.fst (FixedCenter.Large.target (prismMap (m+2) M)) (fun _ => betaChi)
      (Charge.lateralTable (fun _ => μ)) =
    Real.log (cycle (prior (ZMod M × ZMod M) 2)
      (layerKernel betaChi (fun _ => (plane axes).turn) (fun _ => μ)
        (sectionPotential 2 betaChi M)) m) -
    Real.log (cycle (prior (ZMod M × ZMod M) 2)
      (layerKernel betaChi (fun _ => (plane axes).turn) 0 (sectionPotential 2 betaChi M)) m) := by
  rw [← Charge.torusGain_prism betaChi_pos.le axes, torusGain, FixedCenter.Large.gain, ← Cylinder.exchange_torus,
    Cylinder.ratio_eq, ← Cylinder.twisted_zero (N := 2) 0 1]
  exact (Real.log_div (Cylinder.twisted_pos axes _ _ (fun _ => betaChi_pos.le) _).ne'
    (Cylinder.twisted_pos axes _ _ (fun _ => betaChi_pos.le) _).ne').symm

theorem periodic_limit (μ : ℝ) (M : ℕ) [NeZero M] :
    Tendsto (fun m : ℕ => value Prod.fst (FixedCenter.Large.target (prismMap (m+2) M))
      (fun _ => betaChi) (Charge.lateralTable (fun _ => μ)) / (m + 2 : ℝ)) atTop
      (𝓝 ((M : ℝ) ^ 2 * (sectionLog betaChi axes 0 μ M - sectionLog betaChi axes 0 0 M))) := by
  have he : Stiffness.Slab.fieldPotential (N := 2) betaChi 0 0 M =
      sectionPotential 2 betaChi M := by
    ext s
    simp [Stiffness.Slab.fieldPotential]
  have hM : 0 < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  simp only [sectionLog, he, ← sub_div, mul_div_cancel₀ _ (pow_pos hM 2).ne']
  have ht (t : ℝ) := tendsto_log_cycle betaChi_pos.le
    (fun _ => (plane axes).turn) (fun _ => t) (sectionPotential 2 betaChi M)
  refine ((ht μ).sub (ht 0)).congr fun m => ?_
  rw [periodic_cycle, sub_div]
  rfl

theorem level_le {R : ℕ} {K : ℕ} (hk : 1 ≤ K) (hM : M = K * (2 * (4 * R) + 1)) (μ : ℝ) :
    sectionGain R μ ≤ (8 * R + 1 : ℝ) ^ 2 *
      (sectionLog betaChi axes 0 μ M - sectionLog betaChi axes 0 0 M) := by
  have hh := (free_limit R μ).const_mul (Fintype.card (Fin K × Fin K) : ℝ)
  have h := le_of_tendsto_of_tendsto' hh (periodic_limit μ M) fun m => by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (tiled (Cylinder.tiling 0 hM) (m+1) μ) (by positivity)
  rw [Fintype.card_prod, Fintype.card_fin, ← sq, Nat.cast_pow] at h
  have he : (M : ℝ) = K * (8 * R + 1 : ℝ) := by
    rw [hM]
    push_cast
    ring
  rw [he, mul_pow, mul_assoc] at h
  exact le_of_mul_le_mul_left h (pow_pos (Nat.cast_pos.mpr hk) _)

end Tile

/-- The actual free-section pressure gain has no seam correction. -/
theorem sectionGain_le (R : ℕ) (μ : ℝ) :
    sectionGain R μ ≤ (8 * R + 1 : ℝ) ^ 2 * pressure μ := by
  let M (j : ℕ) := (j + 1) * (2 * (4 * R) + 1)
  have (j : ℕ) : NeZero (M j) := ⟨by unfold M; positivity⟩
  have hm : Tendsto M atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
      (tendsto_add_atTop_nat 1)
  have ht (t : ℝ) := Susceptibility.Section.tendsto_along betaChi_pos.le axes 0 t hm
  exact ge_of_tendsto' (((ht μ).sub (ht 0)).const_mul _) fun j =>
    Tile.level_le (R := R) (M := M j) (Nat.succ_pos j) rfl μ

theorem width_comparison : WidthComparison := fun R _ μ _ => sectionGain_le R μ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist
