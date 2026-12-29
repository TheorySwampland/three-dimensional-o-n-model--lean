module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.Coefficient

/-! The three integrated coefficients come from one square on the
same two angular copies. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response

open Filter MeasureTheory QFTInfra.Foundation Critical.Interaction
open Thermal.Dose.Leg (Magnetic Geometry)
open Thermal.Dose.Neutral.Dipole (vacuum)
open Thermal.Dose.Neutral.Replica (Square)
open Angular.Lattice (Probe DoubleAngle Packet Zone)
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Δ : ℝ} {n m : ℕ}
    {ι : Type*} {l : Filter ι} {A : Data ι} {x : Magnetic K Δ}
    {q : Fin m → Bool} {v : Config 2 m → ℝ}

private theorem packet_pair {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {α : ℝ}
    (P : Packet α μ) (ξ : Probe) (E : DoubleAngle →L[ℝ] ℝ) (B : DoubleAngle) :
    E (P.read ξ * B) = ∫ u, E (P.sample ξ u * B) ∂μ := by
  let T := E.comp (ContinuousLinearMap.mul ℝ DoubleAngle B)
  simpa only [T,ContinuousLinearMap.comp_apply,ContinuousLinearMap.mul_apply',mul_comm B,
    Lattice.Packet.read] using (T.integral_comp_comm (P.integrable_sample ξ)).symm

variable (Z : Zone) {κ : Location → ℝ} (hκ : Continuous κ)

def multiplier (t : ℝ) (ξ : Probe) : DoubleAngle :=
  Z.multiplier (α := 1) zero_lt_one (by norm_num) (hκ.comp continuous_subtypeVal) t ξ

theorem multiplier_square (t : ℝ) (ξ : Probe) : Square (multiplier Z hκ t ξ) :=
  Z.square_multiplier zero_lt_one (by norm_num) (hκ.comp continuous_subtypeVal) t ξ

private theorem pair_one (ξ : Probe) (E : DoubleAngle →L[ℝ] ℝ) (B : DoubleAngle) :
    E ((Z.one 1 (hκ.comp continuous_subtypeVal)).read ξ * B) =
      ∫ u in Z.site, κ u * E
        (Lattice.tensor (ξ.mode ![true,false] (two u)) (ξ.mode ![true,false] (two u)) * B) := by
  rw [packet_pair,← Z.first]
  refine integral_congr_ae (.of_forall fun u => ?_)
  change E ((κ u.val • Lattice.tensor (ξ.mode ![true,false] (two u.val))
    (ξ.mode ![true,false] (two u.val))) * B) = _
  rw [smul_mul_assoc,map_smul,smul_eq_mul]

private theorem pair_twin (ξ : Probe) (E : DoubleAngle →L[ℝ] ℝ) (B : DoubleAngle) (b : Bool) :
    E ((Z.twin (α := 1) zero_lt_one (by norm_num) (hκ.comp continuous_subtypeVal) b).read ξ * B) =
      ∫ u in Z.clear, (κ u.1 * κ u.2) * E
        (Lattice.tensor (ξ.mode (signs4 b) (four u)) (ξ.mode (signs4 (!b)) (four u)) * B) := by
  rw [packet_pair,← Z.second]
  refine integral_congr_ae (.of_forall fun u => ?_)
  change E (((κ u.val.1 * κ u.val.2) • Lattice.tensor (ξ.mode (signs4 b) (four u.val))
    (ξ.mode (signs4 (!b)) (four u.val))) * B) = _
  rw [smul_mul_assoc,map_smul,smul_eq_mul]

def entry (x : Magnetic K Δ) (p p' : Fin n → Bool) (q : Fin m → Bool)
    (u : Config 2 n) (z : Config 2 m) : ℝ :=
  ⟪Double.wedge (vacuum K Δ) x,alternate K Δ p p' q u z⟫_ℝ

def cylinder (x : Magnetic K Δ) (q : Fin m → Bool) (t : ℝ) (z : Config 2 m) :=
  ⟪Double.wedge (vacuum K Δ) x,Double.wedge (vacuum K Δ) (point K Δ q z)⟫_ℝ +
  (2*t) * (∫ u in Z.site, κ u * entry x ![true,false] ![true,false] q (two u) z) +
  (t^2 * (1/2:ℝ)) * ((∫ u in Z.clear, (κ u.1 * κ u.2) *
    entry x (signs4 true) (signs4 false) q (four u) z) + ∫ u in Z.clear,
    (κ u.1 * κ u.2) * entry x (signs4 false) (signs4 true) q (four u) z)

variable {Z hκ}

private theorem move_weight {Y : Type} [MeasurableSpace Y] {μ : Measure Y}
    (c : ℝ) (f g : Y → ℝ) :
    (∫ u, (f u * c) * g u ∂μ) = c * ∫ u, f u * g u ∂μ := by
  rw [← integral_const_mul]
  exact integral_congr_ae (.of_forall fun _ => by ring)

theorem Source.polynomial [l.NeBot] (h : Source l A x) (g : Geometry K Δ)
    (hκs : tsupport κ ⊆ Z.site) (hv : WindowWeight v)
    (hg : ∀ z ∈ tsupport v, Stress.Insertion.Radial.Good z) (t : ℝ) :
    Report l volume
      (fun i z => v z * A.pair i (multiplier Z hκ t (A.probe i) *
        cut ((A.probe i).mode q z)))
      (fun z => v z * cylinder Z (κ := κ) x q t z) := by
  have h₀ := h.constant_report (q := q) g hv hg
  have h₁ := h.first_report (q := q) Z hκ hκs hv
  have h₂ := h.second_report (q := q) Z hκ hκs hv true
  have h₃ := h.second_report (q := q) Z hκ hκs hv false
  apply ((h₀.add (h₁.mul (2*t))).add ((h₂.add h₃).mul (t^2 * (1/2:ℝ)))).congr
  · intro i z
    rw [multiplier,Lattice.Zone.multiplier]
    simp only [add_mul,one_mul,smul_mul_assoc,map_add,map_smul,smul_eq_mul]
    rw [pair_one Z hκ,pair_twin Z hκ,pair_twin Z hκ]
    simp only [move_weight,Bool.not_true,Bool.not_false]
    ring
  · intro z
    simp only [cylinder,entry,Bool.not_true,Bool.not_false,move_weight]
    ring

include hκ in
theorem Source.polynomial_nonneg [l.NeBot] (h : Source l A x) (g : Geometry K Δ)
    (hκs : tsupport κ ⊆ Z.site) (hv : WindowWeight v) (hv₀ : ∀ z, 0 ≤ v z)
    (hg : ∀ z ∈ tsupport v, Stress.Insertion.Radial.Good z) (t : ℝ) :
    0 ≤ ∫ z, v z * cylinder Z (κ := κ) x q t z := by
  apply ge_of_tendsto (h.polynomial (q := q) g hκs hv hg t).limit
  filter_upwards [h.sign] with i hi
  apply integral_nonneg
  intro z
  by_cases hz : z ∈ tsupport v
  · apply mul_nonneg (hv₀ _)
    let a : Sheet := ⟨m,q,z,hg z hz⟩
    have hn := hi _ ((multiplier_square Z hκ t (A.probe i)).mul (square_cut (A.probe i) a))
    simpa only [mul_neg,map_neg,neg_nonpos] using hn
  simp [image_eq_zero_of_notMem_tsupport hz]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response
end
