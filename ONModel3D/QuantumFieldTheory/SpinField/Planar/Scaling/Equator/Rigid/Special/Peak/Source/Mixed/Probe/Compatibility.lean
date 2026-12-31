module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Probe.Monomial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Sector
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Scale
import Mathlib.Tactic.Positivity

/-! A finite stress template can use its own local rounding rule.
Its translated mixed value is unchanged in the lattice limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Probe

open Filter MeasureTheory Real Set
open Critical NonGaussian Stress.Fixed Stress.Fixed.Construction
open QFTInfra.Foundation (Point Config)
open Stress.Fixed.Construction.Response (mesh)
open Thermal.Exclusion.Detection.Mixing (Priced)
open Peak.Wall (terminal tendsto_terminal)
open Axis.Purity.Insert (Grid Column)
open Selection.Network.Eliminate.Origin.Cap.Traction (scaled_ball)
open Selection.Network.Eliminate.Origin.Cap.Traction renaming scaled → scaledTemplate
open scoped Topology

variable {u : Ultrafilter ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {hν : IsFreeBoundaryState betaChi ν} {t : ℕ → ℝ} {g : Grid hν u t}
    {X : ℕ → Observable} {m : ℕ}

open Selection.Network.Mobius.Table (monic sample sample_add sample_smul sample_zero sample_push
  place Clean clean_induction word)
open QFTInfra.LatticeMaximalCorrelation (shift)

variable {n : ℕ} {y : Point 2} {z : Config 2 m} {p : ℕ → Fin m → Site}
    {ξ τ : ℕ → Point 2 → Site} {U : Set (Point 2)} {Δ : ℝ}

variable {A : Table u ν t X} {Z S : Selection.Network.Mobius.Table}

theorem observe_add (hx : Scalar u t X) (g : Grid hν u t) (v : Fin m → Symbol)
    (p : ℕ → Fin m → Site) (ξ : ℕ → Point 2 → Site) (S Z : Selection.Network.Mobius.Table) :
    observe g X v p ξ (S + Z) =ᶠ[u] observe g X v p ξ S + observe g X v p ξ Z := by
  filter_upwards [hx.bounded] with i hi
  unfold observe
  have he : g.read ξ (S+Z) i = g.read ξ S i + g.read ξ Z i := sample_add _ _
  rw [he,Pi.add_apply]
  exact Gap.pairing_add _ (g.bounded _ _ _) (g.bounded _ _ _)
    (Transfer.group_bounded (fun j => slot_bounded hi _) _ _)

theorem observe_smul (g : Grid hν u t) (X : ℕ → Observable) (v : Fin m → Symbol)
    (p : ℕ → Fin m → Site) (ξ : ℕ → Point 2 → Site) (a : ℝ) (Z : Selection.Network.Mobius.Table) :
    observe g X v p ξ (a • Z) = a • observe g X v p ξ Z := by
  funext i
  unfold observe
  have he : g.read ξ (a • Z) i = a • g.read ξ Z i := sample_smul _ _
  rw [he]
  exact Gap.pairing_smul ..

theorem compatibility (g : Grid hν u t) (A : Table u ν t X) (v : Fin m → Symbol)
    (hx : Scalar u t X) (hP : g.Q ∈ primaryLaws ν g.F g.p)
    (hs : Critical.Interaction.Scales g.Q Δ) (hz : Function.Injective z)
    (hp : approaches u t p z) (hZ : Z ∈ Clean U) (hy : ∀ x ∈ U, ∀ i, x + y ≠ z i)
    (hξ : ∀ x : Point 2, Tendsto (fun i => Stress.position (mesh (terminal (t i))) (ξ i x)) u
      (𝓝 (x + y)))
    (hτ : ∀ x : Point 2, Tendsto (fun i => Stress.position (mesh (terminal (t i))) (τ i x)) u
      (𝓝 (x + y))) :
    Tendsto (observe g X v p ξ Z - observe g X v p τ Z) u (𝓝 0) := by
  classical
  refine clean_induction (p := fun T => Tendsto (observe g X v p ξ T - observe g X v p τ T)
    u (𝓝 0)) hZ ?_ ?_ ?_ ?_
  · intro s hs₁ hi
    let e := s.equivFin.symm
    let l := fun i => (e i).val.1
    let w := fun i => (e i).val.2
    have hw : Selection.Network.Mobius.Table.word s = monic l w := by
      rw [Selection.Network.Mobius.Table.word, ← Finset.prod_attach]
      exact (Equiv.prod_comp e (fun a : s => (MvPolynomial.X a.val : Selection.Network.Mobius.Table))).symm
    have hi' : Function.Injective (Fin.append (fun i => w i + y) z) := by
      refine Fin.append_injective_iff.mpr ⟨fun i j he => ?_,hz,fun i => hy _ (hs₁ _ (e i).property)⟩
      exact e.injective (Subtype.ext (hi (e i).property (e j).property (add_right_cancel he)))
    rw [hw]
    have h₁ := monic_limit g A v hP hs hp l w hi' (ξ := ξ)
      (tendsto_pi_nhds.mpr fun i => hξ (w i))
    have h₂ := monic_limit g A v hP hs hp l w hi' (ξ := τ)
      (tendsto_pi_nhds.mpr fun i => hτ (w i))
    simpa only [sub_self,Pi.sub_def] using h₁.sub h₂
  · have he (f : ℕ → Point 2 → Site) : observe g X v p f 0 = 0 := by
      funext i
      simp [observe,Grid.read,sample_zero,Gap.pairing]
    rw [he,he,sub_self]
    exact tendsto_const_nhds
  · intro S T hS hT
    have hl := hS.add hT
    rw [add_zero] at hl
    refine hl.congr' ?_
    filter_upwards [observe_add hx g v p ξ S T, observe_add hx g v p τ S T] with i h₁ h₂
    simp only [Pi.sub_apply,h₁,h₂,Pi.add_apply]
    ring
  · intro a T hT
    have hl := hT.const_mul a
    rw [mul_zero] at hl
    refine hl.congr fun i => ?_
    simp only [observe_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_sub]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Probe
end
