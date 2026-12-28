module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Sparse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Contest

/-! The independent preparations use a shared family of radial tests.
Neither a common lattice threshold nor a uniform positive lower bound
on their dimensions is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Function
open scoped Classical Topology
open Selection.Threshold (Fiber)
open Wall (Pair)
open Wall.Separation
open Axial (far)

variable {ι Γ : Type*} [AddCommGroup Γ] {l : Filter ι} {N : ι → ℕ} {P : Fiber}
  {C : ℕ → Frame P l} {m : ℕ} {t : ℝ}
  {K : Family N Axial.width} {χ ψ : P.Charge} {M B : ℝ}

/-- The forward and adjoint windows have identical scaling dimension. -/
structure Prepared (C : ℕ → Frame P l) (χ : P.Charge) (K : Family N Axial.width) : Prop where
  positive : 0 < P.bottom χ
  grounded : Grounded C χ K
  forward : ∃ M, Preparation P χ l atTop N Axial.width K M
  back : ∃ (ψ : P.Charge) (B : ℝ), P.bottom ψ = P.bottom χ ∧
    Preparation P ψ l atTop N Axial.width (Axial.conjugate K) B

theorem prepared {x : Mixing.Resolution P} (hd : 0 < P.bottom χ) (he : P.bottom ψ = P.bottom χ)
    (hp : Point P χ l atTop N Axial.width x K M)
    (hb : Preparation P ψ l atTop N Axial.width (Axial.conjugate K) B)
    (hg : Grounded C χ K) : Prepared C χ K :=
  ⟨hd,hg,⟨_,hp.preparation hd.le⟩,ψ,B,he,hb⟩

variable {g : {k : Γ // k ≠ 0} → P.Charge}
  {J : {k : Γ // k ≠ 0} → Family N Axial.width}
  {G : ℕ × ι → Γ → Pair} {k : Γ}

theorem contest (hn : Tendsto N l atTop) (ht : 0 < t) (hy : 2*t < far m)
    (hk : k ≠ 0) (hg : Injective g)
    (hp : ∀ c, Prepared C (g c) (J c))
    (hu : ∀ z, (G z 0).X = 1 ∧ (G z 0).Y = 1)
    (hr : ∀ c, Readout l N (P.bottom (g c)) (J c) m (fun z => G z c.val)) :
    Patch.Contest (atTop.curry l) G k (fun z => box ⌊t * N z.2⌋₊) := by
  refine ⟨hu,?_,?_,?_⟩
  · intro a
    by_cases ha : a = 0
    · subst a
      refine .of_forall fun z => ?_
      rw [(hu z).1,(hu z).2]
      exact ⟨fun _ _ _ => rfl,fun _ _ _ => rfl⟩
    exact (hr ⟨a,ha⟩).support hn ht hy
  · intro a ha
    obtain ⟨hd,_,⟨M,hm⟩,ψ,B,he,hb⟩ := hp ⟨a,ha⟩
    exact (hr ⟨a,ha⟩).mean hn hd hm hb he
  · intro a ha he
    have hne : g ⟨a,ha⟩ ≠ g ⟨k,hk⟩ := fun h => he (congrArg Subtype.val (hg h))
    exact (hr ⟨a,ha⟩).both (hr ⟨k,hk⟩) hn (hp _).grounded (hp _).grounded hne

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross
end
