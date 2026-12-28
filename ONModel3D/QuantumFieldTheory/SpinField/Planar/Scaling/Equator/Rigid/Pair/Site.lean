module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Pair.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Reciprocal
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Full

/-! Local high even words in the lattice axial unit suffice for
selection. There is no test at coincident sites in this criterion, and
its input involves neither a probe field nor a candidate limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid

open Critical Critical.Interaction Collision Filter NonGaussian Threshold QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (isOpen_setOf_injective_config)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {η : ℝ} {n : ℕ} {x : Config 2 n}

/-- Point readings at integer radii, divided by the actual correlation
of one component across a lattice interval of that length. -/
def siteReading (ν : State) (l : Fin n → Fin 2) (x : Config 2 n) (j : ℕ) :=
  if hj : 0 < j then (Real.sqrt (axial ν j / 2))⁻¹ ^ n *
    spinMoment ν l (Collision.cell (reciprocal j hj) ∘ x) else 0

/-- A neighborhood can be chosen separately at each length and color
word. The Cauchy bounds need not be uniform on that neighborhood. -/
def SiteCauchy (ν : State) : Prop :=
  ∀ n : ℕ, 4 ≤ n → Even n → ∀ l : Fin n → Fin 2,
    ∃ x : Config 2 n, Function.Injective x ∧ ∀ᶠ y in 𝓝 x, CauchySeq (siteReading ν l y)

variable (hg : Growth ν η) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0)

include hg hν hS hp

theorem Growth.siteReading_limit (hQ : Q ∈ clusterLaws ν S p)
    (l : Fin n → Fin 2) (hx : Function.Injective x) (hc : CauchySeq (siteReading ν l x)) :
    Tendsto (siteReading ν l x) atTop (𝓝 (normalizedKernel Q n l x)) := by
  obtain ⟨c, hl⟩ := cauchySeq_tendsto_of_complete hc
  obtain ⟨u, hu, ht, h⟩ := Law.reciprocal_cluster hν hS hp hQ
  have ha : Vanishing (fun j => reciprocal (u j) (hu j)) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp ht)
  have hs := axialUnit_kernel hν hS hp ha h (hg.unit hν hS hp hQ) l hx
    (Magnetic.rounded_limit ha (Y := fun _ => x) tendsto_const_nhds)
  suffices he : normalizedKernel Q n l x = c by rwa [he]
  refine tendsto_nhds_unique_of_eventuallyEq hs (hl.comp ht) (Eventually.of_forall fun j => ?_)
  simp only [Function.comp_apply, siteReading, dite_eq_left (hu j), axialUnit, reciprocal]
  rw [meshRadius_reciprocal _ (hu j)]

theorem Growth.subsingleton_of_sites (hc : SiteCauchy ν) :
    (clusterLaws ν S p).Subsingleton := by
  intro P hP Q hQ
  apply hg.eq_of_normalized hν hS hp hP hQ
  intro n hn he l
  obtain ⟨x, hx, hw⟩ := hc n hn he l
  refine ⟨x, hx, ?_⟩
  filter_upwards [hw, (isOpen_setOf_injective_config 2 n).eventually_mem hx] with y hy hi
  exact tendsto_nhds_unique (hg.siteReading_limit hν hS hp hP l hi hy)
    (hg.siteReading_limit hν hS hp hQ l hi hy)

theorem Growth.axial_limit_of_sites (hc : SiteCauchy ν) (hQ : Q ∈ clusterLaws ν S p) :
    HasFieldLimit atBot (law ν S (axialUnit hν)) (normalizedLaw Q) := by
  have hl := full_of_subsingleton hν hS hp (hg.subsingleton_of_sites hν hS hp hc) hQ
  have hu := hg.unit hν hS hp hQ
  have hx (a : ℕ → Spacing) (ha : Tendsto a atTop atBot) :
      HasFieldLimit atTop (fun i => law ν S (axialUnit hν) (a i)) (normalizedLaw Q) :=
    axialUnit_limit hν hS hp (tendsto_spacing_zero.comp ha) (hl.1.comp ha) hu
  obtain ⟨a, ha⟩ := (atBot : Filter Spacing).exists_seq_tendsto
  refine ⟨tendsto_of_seq_tendsto fun b hb => (hx b hb).1, fun n f =>
    ⟨((hx a ha).2 n f).1, fun c => integrable_law ν hS _ c n f, ?_⟩⟩
  exact tendsto_of_seq_tendsto fun b hb => ((hx b hb).2 n f).2.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid
end
