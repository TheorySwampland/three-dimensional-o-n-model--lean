module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Grid.Gradient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Grid.Overlap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Matching

/-!
# Local current estimates in a field-free cube

The support and empty-buffer hypotheses are used only for nodes with
nonzero first difference. Elsewhere the current has zero coefficient.
-/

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

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {C t : ℝ} {M : ℕ}
    {w : Site → ℝ} {a : Fin 3}

def Reads (ν : ProbabilityMeasure (SpinConfiguration 2)) (C : ℝ) (M r : ℕ) : Prop :=
  ∀ R : ℕ, 64 * (M*r) ≤ R → ∀ (o : ↥(Pressure.volume R)) (t : ℝ), 0 < t →
    ∀ w : Site → ℝ, 0 ≤ w → (∀ x ∉ Pressure.middle R, w x = 0) →
    ∀ y : Site, move y (box (8*(M*r))) ⊆ Pressure.middle R →
      (∀ x ∈ move y (box (8*(M*r))), w x = 0) →
    ∀ a : Fin 3,
      |read o t w y (Flow.J r a)| ≤ C *
        ((∑ i ∈ region (Pressure.volume R) (move y (box (18*r))), response o t w i) /
          Report.unit ν r + 1 / (M:ℝ)^12)

def Local (ν : ProbabilityMeasure (SpinConfiguration 2)) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 128 ≤ M → ∀ᶠ r : ℕ in atTop, Reads ν C M r

def dose (ν : ProbabilityMeasure (SpinConfiguration 2)) (L : ℕ) := 1 / Report.unit ν L

theorem dose_pos (hν : IsFreeBoundaryState betaChi ν) (hL : 0 < L) :
    0 < dose ν L := one_div_pos.mpr (Report.unit_pos hν hL)

theorem read_sub {X Y : Observable} (hx : Continuous X) (hy : Continuous Y)
    (o : ↥(Pressure.volume R)) (t : ℝ) (w : Site → ℝ) (x : Site) :
    read o t w x (X - Y) = read o t w x X - read o t w x Y := by
  let T := tilted o t w
  let F (Z : Observable) := sample (Pressure.volume R)
    (fun σ => Z (QFTInfra.Lattice.MaximalCorrelation.translate x σ))
  have hi (Z : Observable) (h : Continuous Z) :
      Integrable (fun z => F Z z * T z) (XY.product ↥(Pressure.volume R)) :=
    ((continuous_sample (continuous_at_node x h)).mul
      (continuous_tilted o t w)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hs (z) : F (X-Y) z * T z = F X z * T z - F Y z * T z := sub_mul _ _ _
  change (∫ z, F (X-Y) z * T z ∂XY.product _) / (∫ z, T z ∂XY.product _) = _
  simp_rw [hs]
  rw [integral_sub (hi _ hx) (hi _ hy), sub_div]
  rfl

theorem node_estimate (hν : IsFreeBoundaryState betaChi ν)
    (h : Scale r (M*r) R) (hS : S ∈ states R (M*r))
    (hc : 0 ≤ C) (hread : Reads ν C M r)
    (o : ↥(Pressure.volume R)) (ht : 0 < t) (j : Site) (a : Fin 3) :
    let L := M*r
    let δ := dose ν L
    |delta R L r S a j * read o t (bias L δ S) (center r j) (Flow.J r a)| ≤
      25 * L / (R:ℝ) * (C *
        (amount R L r (Pressure.volume R) (localResponse o L t δ S) j / Report.unit ν r +
          1 / (M:ℝ)^12)) := by
  intro L δ
  have hδ : 0 < δ := dose_pos hν h.block
  by_cases hd : delta R L r S a j = 0
  · rw [hd, zero_mul, abs_zero]
    have hu := Report.unit_pos hν h.pos
    have hi : 0 ≤ amount R L r (Pressure.volume R) (localResponse o L t δ S) j :=
      amount_nonneg (response_nonneg o ht.le _) _ _ _ _
    positivity
  · rw [abs_mul, amount_eq h hd]
    refine mul_le_mul (delta_le h _ _ _) ?_ (abs_nonneg _) (by positivity)
    exact hread R h.large o t ht _ (bias_nonneg hδ.le L S)
      (bias_support h.block h.large hS _) (center r j)
      (fun _ hx => zone_middle (delta_zone h hd hx))
      (fun _ hx => ite_eq_right (delta_off h hS hd hx)) a

end Grid

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen
end
