module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Distance.Spread
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Fusion.Source
import Mathlib.Tactic.Linarith

/-! Recover the positive connected-component envelope before the
terms at a parent support are added with signs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Distance


open Reference Translation.Vacuum Fusion Finset
open Real (exp)
open scoped Classical

variable {I J X A F : Type} [CommSemiring A]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {G : Gas I} {H : Gas X} {S : Finset I} {T : Finset (Finset X)}
    {P : J → Type} [∀ j, NormedAddCommGroup (P j)] [∀ j, NormedSpace ℂ (P j)]
    {d : I → ℕ} {l : J → ℕ} {U : I → Finset X} {N : X → Finset X}
    {B α : ℝ} {K : ∀ j, P j → A} {Y : Finset X → A →+ F}
    {r : Registration (blocks G) (pieces G S) H T J}

omit [∀ j, NormedSpace ℂ (P j)] in
theorem envelope {Z : Type} {U : I → Finset Z} {G₀ : Gas I} {E : Gas (Atom I)}
    {r : Registration (blocks E) (Translation.Vacuum.next E G₀ S) H T J}
    {a : I → ℂ} {rank : I → ℕ} {b C : ℝ}
    {M : Z → Finset Z}
    (s : r.Sizing U d b C) {p : ∀ j, P j}
    (hv : Local G₀ S U M d b a) (hr : Set.InjOn rank ↑S)
    (hp : s.Initial a rank p) :
    Budget (touch H r.site) r.domain r.site s.l (Registration.scaled p s.α s.l) (2*C) := by
  obtain ⟨W,hw,hx,hy⟩ := hp
  have hb := budget hv hr hw hx s.R s.positive s.children s.contact s.nearby s.lower
    (by linarith only [s.upper])
  have hn (j : J) : 0 ≤ Registration.scaled p s.α s.l j :=
    mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
  refine rooted hn (mul_nonneg zero_le_two s.lower) s.upper
    (hb.assign r.inside hn s.inside (r.allocation hb.nonneg hy s.allocate))
    ?_ s.capacity s.size
  intro i hi j _ he
  rcases he with rfl|he
  · obtain ⟨x,hx⟩ := r.place.occupied i hi
    exact ⟨x,hx,x,s.cover x x (H.self _),hx⟩
  by_contra h
  exact he fun x hx y hy hxy => h ⟨x,hx,y,s.cover _ _ hxy,hy⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Distance
end
