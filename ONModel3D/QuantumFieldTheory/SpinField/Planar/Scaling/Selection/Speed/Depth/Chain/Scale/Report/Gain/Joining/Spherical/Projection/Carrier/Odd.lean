module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Carrier.Rule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.First.Restrict
import Mathlib.Tactic.Positivity

/-! The first odd window has the same normalized high decay
for the measured graph and the regular model. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

namespace Carrier

variable {E G U V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {C : ℝ}

variable {J W : Type} [NormedAddCommGroup J] [NormedSpace ℝ J]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {P : E →L[ℝ] U} {S : U →L[ℝ] E} {L : U →L[ℝ] U} {T : E →L[ℝ] E}
    {D : State E G →L[ℝ] State E G} {K r R : ℝ}
    {a : Projection.Section E V} {b : Projection.Section U J}

open QFTInfra.Foundation (Point)

variable {A : J ≃L[ℝ] J} {z : Point 2} {c t N Δ γ : ℝ}
    (u : Entry G a.push (a.insert b S) R)
    (v : Entry G a.pull (a.push.comp (a.insert b S)) R)
    (p : Projection.Section J W) {Z : W ≃L[ℝ] W}

def oddPrice (G : Type) [NormedAddCommGroup G] [NormedSpace ℝ G]
    (a : Projection.Section E V) (b : Projection.Section U J)
    (P : E →L[ℝ] U) (S : U →L[ℝ] E) (K R : ℝ) :=
  2*estimateCost a b S K R * First.overhead (coordinate (G := G) (a.read b P))
    (insert (a.insert b S))

theorem odd (w : Tracks P S L T D K r) (hr : 0 ≤ r)
    (hf : a.Fits b P) (h : ∀ x, P (S x) = x)
    (hA : ∀ y, L (b.push y) = b.push (A y)) (hi : r*‖A.symm.toContinuousLinearMap‖ ≤ 1)
    (Y : J →L[ℝ] V) (hy : ∀ y, a.part T (a.insert b S y) = Y (A y))
    (hc : ‖z‖ ≤ c → ‖1-(a.read b P).comp Y‖ ≤ 1/2)
    (hp : ‖p.push‖ ≤ 1) (ho : ‖p.pull‖ ≤ 1) (he : ∀ y, p.push (Z y) = A (p.push y))
    (hn : 1 ≤ N) (ht : 0 < t) (ht' : t*N^(3-Δ) ≤ 2)
    (hh : r ≤ N^(-γ)) (hl : ∀ x, p.pull x = 0 → ‖A x‖ ≤ N^(-γ) * ‖x‖) :
    Aligned (p.pull.comp (a.read b P)) ((a.insert b S).comp p.push)
      (t • a.part T) (t • pass u v D) z (N^(-(3+γ-Δ))) c (oddPrice G a b P S K R) := by
  let q := a.read b P
  let s := a.insert b S
  let l := layer u v w hr hf h (q := q) (fun _ h₀ => hf.high h₀)
    (fun _ => rfl) (hf.project h) A hA hi
  have hk : 1 ≤ estimateCost a b S K R := le_max_left ..
  obtain ⟨l',hl'⟩ := l.recover p hp he hk hn ht ht' hh hl
  have hK := zero_le_one.trans hk
  refine aligned l' (by unfold oddPrice First.overhead; positivity) ?_ ?_
  · intro y
    change t • (pass u v D (pure (s (p.push y)))).1.1 = t • a.pull (T (a.push (s (p.push y))))
    rw [pass_reg u v _ w (u.rep _)]
  intro hz
  rw [hl']
  refine l.near p hp ho ?_
  change ‖1-(coordinate q).comp (Tracks.shape (pass u v D) s A)‖ ≤ _
  rw [shape_read u v w A Y hy]
  exact hc hz

end Carrier


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
