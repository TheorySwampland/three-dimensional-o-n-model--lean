module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Measurement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Dual.Variable.Pair

/-! Read a variable local observable at every fixed fraction of its
reference scale, keeping its own reference norm in the denominator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Variable

open Critical Critical.Interaction MeasureTheory Filter StatisticalMechanics
open NonGaussian (betaChi)
open Planar.Recovery
open Thermal.Bond (Magnetic Observable Vector width ball probe exterior_pair)
open Thermal.Bond.Single
open Thermal.Bond.Single.Barrier.Compact (Weak)
open Thermal.Bond.Single.Barrier.Compact.Variable (Active)
open Thermal.Bond.Single.History.Moment (DX)
open scoped Topology InnerProductSpace BoundedContinuousFunction

variable {ν : Thermal.Bond.State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {u r : ℕ → ℕ} {X : ℕ → Observable} {s : Spacing}
    {p : Ultrafilter ℕ} {ρ K M : ℝ} {n : ℕ}

def original (ν : Thermal.Bond.State) (n : ℕ) (X : Observable) : Vector ν :=
  (DX ν X (width 1 n))⁻¹ • vector ν X

def innerWall (ν : Thermal.Bond.State) (s : Spacing) (n : ℕ) (X : Observable) : Vector ν :=
  (DX ν X (width 1 n))⁻¹ • predicted ν (width (s.val/8) n) X

def response (ν : Thermal.Bond.State) (n : ℕ) (X Y : Observable) : ℝ :=
  ⟪original ν n X,vector ν Y⟫_ℝ

theorem innerWall_norm (X : Observable) (h : 0 < DX ν X (width 1 n)) :
    ‖innerWall ν s n X‖ = DX ν X (width (s.val/8) n) / DX ν X (width 1 n) := by
  rw [innerWall,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h)]
  exact (div_eq_inv_mul _ _).symm

theorem predicted_pair (hν : IsFreeBoundaryState betaChi ν) {a : ℝ} {X Y : Observable}
    (hY : DependsOn Y (ball a : Set Site)ᶜ) :
    ⟪predicted ν a X,vector ν Y⟫_ℝ = ⟪vector ν X,vector ν Y⟫_ℝ := by
  unfold predicted vector
  rw [real_inner_comm,ContinuousMap.inner_toLp,real_inner_comm,ContinuousMap.inner_toLp]
  simp only [starRingEnd_apply,star_trivial,ContinuousMap.coe_mk]
  refine (exterior_pair hν _ X Y ?_).symm
  intro σ η
  apply hY
  intro x hx
  exact dite_eq_right hx

theorem response_pair (hν : IsFreeBoundaryState betaChi ν) {X Y : Observable}
    (hY : Far n s Y) :
    response ν n X Y = ⟪innerWall ν s n X,vector ν Y⟫_ℝ := by
  rw [response,original,innerWall,real_inner_smul_left,real_inner_smul_left,predicted_pair hν hY]

theorem read_pair (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (f : RealTest) {F : Thermal.Bond.Test} {X : Observable} (hn : 0 < n)
    (hF : Outside (s.val/4) F) :
    ⟪innerWall ν s n X,Thermal.Bond.read ν hS f (reciprocal n hn) F⟫_ℝ =
      ⟪original ν n X,Thermal.Bond.read ν hS f (reciprocal n hn) F⟫_ℝ := by
  have hp : 0 < s.val := s.property
  have ho : Outside (s.val/8/4) F := Outer.outside (by linarith only [hp]) hF
  rw [innerWall,original,real_inner_smul_left,real_inner_smul_left,
    Thermal.Bond.Single.Barrier.orthogonal hν hS f hn ho]

def Origin (ν : Thermal.Bond.State) (hS : IsRawField S) (f : RealTest)
    (hu : ∀ i, 0 < u i) (p : Ultrafilter ℕ) (s : Spacing) (X : ℕ → Observable)
    (w : Magnetic Q) : Prop :=
  Weak hS f hu p (fun i => innerWall ν s (u i) (X i)) w

theorem Origin.pair {hS : IsRawField S} {hu : ∀ i, 0 < u i} {w : Magnetic Q}
    (h : Origin ν hS f hu p s X w) (hν : IsFreeBoundaryState betaChi ν)
    {F : Thermal.Bond.Test} (hF : Outside (s.val/4) F) :
    Tendsto (fun i => ⟪original ν (u i) (X i),Thermal.Bond.read ν hS f (reciprocal (u i) (hu i)) F⟫_ℝ)
      p (𝓝 ⟪w,probe Q F⟫_ℝ) :=
  (h F).congr fun i => read_pair hν hS f (hu i) hF

theorem wall_bound (hK : 0 < K) (hM : 0 < M) (ht : Tendsto r (p : Filter ℕ) atTop)
    (hm : ∀ L : ℕ, ∀ᶠ i in p, L*r i ≤ u i)
    (ha : ∀ᶠ i in p, Active ν ρ K M (r i) (u i) (X i)) (hs : s.val ≤ 1) :
    ∀ᶠ i in p, ‖innerWall ν s (u i) (X i)‖ ≤ M*(s.val/8)^(-ρ) := by
  have hp : 0 < s.val/8 := div_pos s.property (by norm_num)
  filter_upwards [Dual.Variable.relative hK hM ht hm ha hp (by linarith only [hs]),
    ht.eventually_gt_atTop 0,ha] with i hi hr hx
  exact (innerWall_norm _ (hx.pos hK hM hr)).trans_le hi

theorem origin (hS : IsRawField S) (h : Realizes ν S f u Q) (hk : (p : Filter ℕ) ≤ atTop)
    (hK : 0 < K) (hM : 0 < M) (ht : Tendsto r (p : Filter ℕ) atTop)
    (hm : ∀ L : ℕ, ∀ᶠ i in p, L*r i ≤ u i)
    (ha : ∀ᶠ i in p, Active ν ρ K M (r i) (u i) (X i)) (hs : s.val ≤ 1) :
    ∃ w : Magnetic Q, ‖w‖ ≤ M*(s.val/8)^(-ρ) ∧ Origin ν hS f h.pos p s X w :=
  Thermal.Bond.Single.Barrier.Compact.weak hS h.limit.1 hk
    (mul_nonneg hM.le (Real.rpow_nonneg (div_nonneg s.property.le (by norm_num)) _))
    (wall_bound hK hM ht hm ha hs)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Variable
end
