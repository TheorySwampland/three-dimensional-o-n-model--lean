module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Record.Peak
import Mathlib.Order.Filter.Ultrafilter.Basic

/-! Restrict records to a geometric chain with a larger fixed step,
then move back any fixed number of steps along the new chain. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact

open Filter MeasureTheory Critical
open Recovery.Layer.Band (Tree.combine)
open Chain (axis radius)
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {b L : ℕ} {l : Ultrafilter ℕ} {j : ℕ → ℕ} {D M : ℕ → ℝ}

/-- Starting at any phase r and keeping every s-th step. -/
theorem radius_subchain (b L s r n : ℕ) :
    radius (radius b 0 s) (radius b L r) n = radius b L (r+s*n) := by
  induction n with
  | zero => simp [radius]
  | succ n ih =>
    rw [radius,ih,radius_combine,Nat.mul_succ,add_assoc]

/-- The larger step is chosen after the cluster law. Fix one residue
class of the indices without disturbing either the height bounds or
the limiting probe law. -/
theorem Peak.thin (h : Peak ν b L l j D M) (ha : Tendsto j l (axis ν S p Q b L))
    {s : ℕ} (hs : 0 < s) :
    ∃ (L' : ℕ) (u : ℕ → ℕ), Peak ν (radius b 0 s) L' l u D M ∧
      Tendsto u l (axis ν S p Q (radius b 0 s) L') := by
  let u (i : ℕ) := j i / s
  have hu : Tendsto u l atTop := tendsto_atTop.mpr fun n =>
    (h.index.eventually_ge_atTop (n*s)).mono fun i hi => (Nat.le_div_iff_mul_le hs).mpr hi
  have hr : ∀ᶠ i in (l : Filter ℕ), ∃ r : Fin s, r.val + s*u i = j i :=
    .of_forall fun i => ⟨⟨j i % s,Nat.mod_lt _ hs⟩,Nat.mod_add_div _ _⟩
  obtain ⟨r,hr⟩ := Ultrafilter.eventually_exists_iff.mp hr
  refine ⟨radius b L r.val,u,⟨hu,h.size,?_,?_⟩,?_⟩
  · filter_upwards [hr,h.tall] with i hi htop
    rw [radius_subchain,hi]
    exact htop
  · intro k
    filter_upwards [hr,h.bound k] with i hi hbound n hn
    rw [radius_subchain]
    exact hbound _ ((Nat.add_le_add_left (Nat.mul_le_mul_left s hn) _).trans_eq hi)
  · refine tendsto_inf.mpr ⟨hu,tendsto_comap_iff.mpr ?_⟩
    refine (tendsto_comap_iff.mp (tendsto_inf.mp ha).2).congr' ?_
    filter_upwards [hr] with i hi
    simp only [Function.comp_apply,Chain.physical,radius_subchain,hi]

/-- At any fixed distance before the record we may start beyond any
fixed initial index. The terminal cell combines exactly from the
earlier cell once the record is sufficiently late. -/
theorem Peak.earlier (h : Peak ν b L l j D M) (t N : ℕ) :
    ∃ u : ℕ → ℕ, (∀ i, N ≤ u i) ∧ Tendsto u l atTop ∧
      (∀ᶠ i in (l : Filter ℕ), u i = Depth.move (-(t:ℤ)) (j i)) ∧
      (∀ k, ∀ᶠ i in (l : Filter ℕ), height ν k (radius b L (u i)) ≤ M k * D i) ∧
      ∀ᶠ i in (l : Filter ℕ),
        D i ≤ height ν 2 (Tree.combine (radius b 0 t) (radius b L (u i))) ∧
        height ν 4 (Tree.combine (radius b 0 t) (radius b L (u i))) ≤ M 4 * D i := by
  let u (i : ℕ) := max N (j i-t)
  have hu : Tendsto u l atTop := tendsto_atTop.mpr fun n =>
    (h.index.eventually_ge_atTop (n+t)).mono fun i hi => by unfold u; omega
  have he : ∀ᶠ i in (l : Filter ℕ), u i + t = j i :=
    (h.index.eventually_ge_atTop (N+t)).mono fun i hi => by unfold u; omega
  refine ⟨u,fun i => le_max_left _ _,hu,?_,?_,?_⟩
  · filter_upwards [he] with i hi
    unfold Depth.move
    omega
  · intro k
    filter_upwards [he,h.bound k] with i hi hb
    exact hb _ (by omega)
  · filter_upwards [he,h.tall,h.bound 4] with i hi ht hb
    rw [radius_combine,hi]
    exact ⟨ht,hb _ le_rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact
end
