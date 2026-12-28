module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Grid.Potential
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Positive.Ward
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Flow.Local

/-! # The angular gradient as a sum of translated unit currents -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen

open Construction Construction.WallGate StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge NonGaussian MeasureTheory Filter
open scoped Topology

namespace Grid

open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff box_card)
open Critical (mem_box_norm)

variable {x y i j : Site} {r L R : ℕ} {S : Finset Site}

open XY.Current (internalBonds mem_internal)

theorem active_bonds (h : Scale r L R) (hd : ∃ a, delta R L r S a j ≠ 0) :
    move (center r j) (box (2*r)) ×ˢ (Finset.univ : Finset (Fin 3)) ⊆
      internalBonds (Pressure.left R) := by
  obtain ⟨a, ha⟩ := hd
  have hm (y : Site) (hy : dist y (center r j) ≤ ↑(8*L:ℕ)) : y ∈ Pressure.left R :=
    Pressure.middle_subset R (zone_middle (delta_zone h ha (mem_move_box.mpr hy)))
  rintro ⟨x,b⟩ he
  have hx := mem_move_box.mp (Finset.mem_product.mp he).1
  have ht : dist (target (x,b)) x ≤ 1 := by
    simp [target, dist_eq_norm, Pi.norm_single]
  have hL : (1:ℝ) ≤ L := by exact_mod_cast h.block
  rw [Nat.cast_mul, Nat.cast_ofNat] at hx
  rw [mem_internal]
  constructor
  · exact hm x (by push_cast; linarith [h.le])
  · apply hm
    push_cast
    exact (dist_triangle _ x _).trans (by linarith [h.le])

theorem shift_bond (i : Fin 3) (x z : Site) (σ : SpinConfiguration 2) :
    Current.bond betaChi i (z + x) σ = Current.bond betaChi i x (QFTInfra.Lattice.MaximalCorrelation.translate z σ) := by
  simp only [Current.bond, Stiffness.current, QFTInfra.Lattice.MaximalCorrelation.translate, add_assoc]

theorem node_sum (h : Scale r L R) (S : Finset Site) (σ : SpinConfiguration 2) (j : Site) :
    (∑ e ∈ internalBonds (Pressure.left R), delta R L r S e.2 j *
      Flow.coeff r e.2 (e.1 - center r j) * Current.bond betaChi e.2 e.1 σ) =
    ∑ a : Fin 3, delta R L r S a j * Flow.J r a (QFTInfra.Lattice.MaximalCorrelation.translate (center r j) σ) := by
  by_cases hd : ∃ a, delta R L r S a j ≠ 0
  · rw [← Finset.sum_subset (active_bonds h hd) ?_, Finset.sum_product, Finset.sum_comm]
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [move, Finset.sum_map, Flow.J, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      change delta R L r S a j * Flow.coeff r a (center r j + x - center r j) *
        Current.bond betaChi a (center r j + x) σ = _
      rw [add_sub_cancel_left, shift_bond, mul_assoc]
    intro e _ he
    have hz : Flow.coeff r e.2 (e.1 - center r j) = 0 := by
      by_contra hne
      exact he (Finset.mem_product.mpr
        ⟨Thin.mem_move_iff.mpr (coeff_local h.pos hne), Finset.mem_univ _⟩)
    rw [hz, mul_zero, zero_mul]
  · push Not at hd
    simp [hd]

theorem gradient_eq (h : Scale r L R) (S : Finset Site) (σ : SpinConfiguration 2) :
    Positive.gradient (Pressure.left R) (potential R L r S) σ =
    ∑ j ∈ nodes R r, ∑ a : Fin 3, delta R L r S a j * Flow.J r a (QFTInfra.Lattice.MaximalCorrelation.translate (center r j) σ) := by
  unfold Positive.gradient
  have he (e : LatticeBond) :
      potential R L r S (target e) - potential R L r S e.1 =
      ∑ j ∈ nodes R r, delta R L r S e.2 j * Flow.coeff r e.2 (e.1 - center r j) :=
    potential_diff h S e.2 e.1
  simp only [he, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => node_sum h S σ j

variable {Ω : Finset Site} {W : (↥Ω → Circle) → ℝ}

theorem average_sum {ι : Type} (I : Finset ι) (hW : Continuous W) (c : ι → ℝ)
    (F : ι → Observable) (hc : ∀ i, Continuous (F i)) :
    Twist.average W (sample Ω (fun σ => ∑ i ∈ I, c i * F i σ)) =
      ∑ i ∈ I, c i * Twist.average W (sample Ω (F i)) := by
  have hi (i) : Integrable (fun z => c i * sample Ω (F i) z * W z) (XY.product ↥Ω) :=
    ((continuous_const.mul (continuous_sample (hc i))).mul hW).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  change Twist.average W (fun z => ∑ i ∈ I, c i * sample Ω (F i) z) = _
  simp only [Twist.average, Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _ => hi i), Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mul_assoc, integral_const_mul, mul_div_assoc]

def tilted (o : ↥(Pressure.volume R)) (t : ℝ) (w : Site → ℝ) :=
  Positive.tilt (Positive.W o) (Positive.v R t + w) (Positive.u R t)

theorem continuous_tilted (o : ↥(Pressure.volume R)) (t : ℝ) (w : Site → ℝ) :
    Continuous (tilted o t w) :=
  (Pressure.continuous_source o (Positive.v R t + w)).fun_mul
    (continuous_finsetSum _ fun i _ => continuous_const.mul
      (XY.continuous_im.comp (continuous_apply i))).rexp

def read (o : ↥(Pressure.volume R)) (t : ℝ) (w : Site → ℝ) (x : Site) (X : Observable) :=
  Twist.average (tilted o t w) (sample _ (fun σ => X (QFTInfra.Lattice.MaximalCorrelation.translate x σ)))

theorem continuous_at_node (x : Site) {X : Observable} (hx : Continuous X) :
    Continuous (fun σ => X (QFTInfra.Lattice.MaximalCorrelation.translate x σ)) :=
  hx.comp (continuous_pi fun i => continuous_apply (x+i))

theorem average_gradient (h : Scale r L R) (S : Finset Site) (o : ↥(Pressure.volume R))
    (t : ℝ) (w : Site → ℝ) :
    Twist.average (tilted o t w)
      (sample _ (Positive.gradient (Pressure.left R) (potential R L r S))) =
      ∑ j ∈ nodes R r, ∑ a : Fin 3,
        delta R L r S a j * read o t w (center r j) (Flow.J r a) := by
  have hh := average_sum (nodes R r ×ˢ (Finset.univ : Finset (Fin 3))) (continuous_tilted o t w)
    (fun p => delta R L r S p.2 p.1)
    (fun p σ => Flow.J r p.2 (QFTInfra.Lattice.MaximalCorrelation.translate (center r p.1) σ))
    (fun p => continuous_at_node _ (Flow.J_continuous _ _))
  simp only [Finset.sum_product, ← gradient_eq h S] at hh
  exact hh

end Grid

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen
end
