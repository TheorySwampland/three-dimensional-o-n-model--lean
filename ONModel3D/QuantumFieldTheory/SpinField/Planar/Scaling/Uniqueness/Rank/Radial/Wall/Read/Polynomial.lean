module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Polynomial.Square
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Reflected.Action

/-! A magnetic monomial in an arbitrary dilated exterior window is a
strong test on the original spin lattices. No boundedness of the row rule
is required for the polynomial reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read

open Critical Critical.Interaction MeasureTheory Filter
open NonGaussian (betaChi)
open QFTInfra.Foundation QFTInfra.CFT
open Thermal.Bond (Magnetic probe Vector Test)
open Thermal.Bond.Single
open Stress (WardMoments magneticExtension)
open Stress.Insertion.Radial (Space flow BoundedOrbit)
open Stress.Multiple.Expansion.Window
open Planar.Recovery.Layer.Match.Sphere (Row)
open Equator.Rigid (normalizedKernel normalizedLaw line)
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {f : RealTest} {Q : FieldLaw 2} {u : ℕ → ℕ} {Δ : ℝ}
    {ι : Type} [Fintype ι] {A : Table ι} {s : Spacing}

open Stress.Shear.Net.Window (Atom reflected)
open Planar.Recovery.Layer.Match.Sphere (quarter)
open Thermal.Bond (Strong read)

theorem strong_product (hS : IsRawField S) (h : Uniqueness.Realizes ν S f u Q)
    {G : Field 2 → ℝ} (hG : Continuous G) {v : Magnetic Q} (he : ⇑v =ᵐ[Q.toMeasure] G)
    {n : ℕ} (T : Fin n → SpinTest 2) (w : ℝ) (hg : ∀ ω, G ω = ∏ i, w * ω (T i)) :
    Strong hS f h.pos
      (fun i => vector ν (reading ν hS f hG (reciprocal (u i) (h.pos i)))) v := by
  intro ε hε
  have ht := cap_tail hG he
  have hh := (tendsto_const_nhds (x := ‖v‖^2)).sub ht
  rw [sub_self] at hh
  obtain ⟨k,hk⟩ := (hh.eventually_lt_const (sq_pos_of_pos hε)).exists
  refine ⟨cap hG k, lt_of_pow_lt_pow_left₀ 2 hε.le ((field_tail hG he k).trans_lt hk),?_⟩
  have hs := (read_limit hS h hG he T w hg).sub
    (Thermal.Bond.tendsto_read_sq ν hS f h.limit.1 (cap hG k))
  filter_upwards [hs.eventually_lt_const hk] with i hi
  exact lt_of_pow_lt_pow_left₀ 2 hε.le ((reading_cost ν hS f hG _ k).trans_lt hi)

theorem polynomial_of_ae (hS : IsRawField S) (h : Uniqueness.Realizes ν S f u Q)
    (s : Spacing) (a : Atom) {v : Magnetic Q}
    (he : RealizesRow (specimen Q Δ s a) v) :
    Strong hS f h.pos (fun i => vector ν (observation ν hS f Q Δ s a (h.pos i))) v := by
  let R := specimen Q Δ s a
  exact strong_product hS h R.continuous_apply he
    (fun i : Fin a.val.n => componentTest (N := 2) (R.color i) (R.test i))
    (gain Q) (fun _ => rfl)

theorem polynomial (_hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (_hf : f ≠ 0) (h : Uniqueness.Realizes ν S f u Q) (hs : Scales Q Δ)
    (hm : Collision.HasProducts (normalizedLaw Q)) (s : Spacing) (a : Atom) :
    Strong hS f h.pos (fun i => vector ν (observation ν hS f Q Δ s a (h.pos i)))
      (action hs s (pull Q (reflected hm Δ 0 quarter a))) :=
  polynomial_of_ae (Δ := Δ) hS h s a (specimen_value hs hm s a)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read
end
