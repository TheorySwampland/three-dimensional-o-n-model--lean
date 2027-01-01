module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Algebra.Exchange
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Visit

/-! A real evaluation through the two stages of retention. The
suppression acts on the original activity before centring. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Interpret

open Finset Reference Translation.Vacuum
open Spherical.Pressure.Fusion
open Shield.Frontier.Letter (Attached)
open scoped Classical

variable {I X J Y σ R : Type} [CommRing R] [Algebra ℝ R] {z : σ → R}
    {G : Gas I} {S : Finset I} {H : Gas X} {T : Finset (Finset X)}
    {a : I → ℂ} {r : I → ℝ} {u : ℝ} {K j : ℕ} {P : Finset Y}
    {f : I → MvPolynomial σ ℂ} {g : I → R}
    {p : J → MvPolynomial σ ℂ} {q : J → R}
    (s : Level G S a H T Y J K j u) (ha : a = fun i => (r i:ℂ))
    (hf : ∀ i ∈ S, Interpret z (f i) (g i))
    (hp : ∀ i ∈ s.r.domain, Interpret z (p i) (q i))

def held (D : Finset I) (r : I → ℝ) (g : I → R) (q : J → R)
    (e : s.Choice P) :=
  component G S r (suppress D g) e.first *
    compatibleProduct (lift (blocks s.F) s.r.label) q e.second

include ha hf in
theorem retain (D : Finset I) (Z : Finset (Atom I)) :
    Interpret z (s.retain D f Z) (component G S r (suppress D g) Z) := by
  subst a
  refine activity (f := suppress D f) s.localGas s.order ?_ Z
  intro i hi
  unfold suppress
  split
  · exact hf i hi
  exact zero _

include ha hf hp

theorem fixed (D : Finset I) (e : s.Choice P) :
    Interpret z (s.fixed D f p e) (held s D r g q e) :=
  (retain s ha hf D e.first).mul (compatible _ fun _ hi => hp _ (mem_over.mp (e.selected hi)).1)

theorem delivered (D : Finset I) (e : s.Choice P) (t : Finset (Finset X)) :
    Interpret z (s.fixed D f p e * ∏ i ∈ t, s.r.result p i)
      (held s D r g q e * ∏ i ∈ t, s.r.result q i) :=
  (fixed s ha hf hp D e).mul (prod fun i _ => result s.r hp i)

theorem ready {D : Finset I} {L : MvPolynomial σ ℂ →ₗ[ℂ] ℂ} {φ : R →ₗ[ℝ] ℝ}
    (hl : Reads z L φ)
    (he : ∀ Z ⊆ atoms G S, Attached s.link (s.near P) Z →
      Exchanges (blocks s.F) (s.live P Z) (component G S r g) (s.r.original q)
        (φ.comp (LinearMap.mul ℝ _ (component G S r (suppress D g) Z)))) :
    s.Ready P D f p L := by
  intro Z hZ hu
  have hv (i : Finset (Atom I)) :
      Interpret z (Translation.Vacuum.activity G s.rank S a f i) (component G S r g i) := by
    subst a
    exact activity s.localGas s.order hf i
  exact exchange (hl.mul (retain s ha hf D Z)) (fun i _ => hv i)
    (fun i _ => registered s.r hp i) (he Z hZ hu)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Interpret
end
