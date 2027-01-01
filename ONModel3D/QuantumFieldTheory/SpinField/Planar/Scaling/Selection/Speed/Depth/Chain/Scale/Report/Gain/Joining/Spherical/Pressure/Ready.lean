module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Trial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Localized

/-! Choose a single controller on the split source and pair it
with the already tuned neutral input. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure

open Reference Reference.Tuning Filter Finset Real
open scoped Topology Classical
open Critical
variable {I X : Type} [Fintype I] [MetricSpace X] {a : Schedule} {R : Mesh I X}
    {d τ : ℝ} {N : ℕ} {Q : FieldLaw 2} {M : SpinTest 2 → ℝ}
    {p : Seminorm ℝ (SpinTest 2)}

open Reference.Intermediate (stop)
variable {P : Prefix a} {W : ℕ → Type*}
    [∀ i, NormedAddCommGroup (W i)] [∀ i, NormedSpace ℝ (W i)]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {w : Tower W N a.r P.C a.L}
    {b : F} {B : ∀ i, W i} {K C H δ A : ℝ}

open Reference.Boundary
variable {V E : Fin (stop P.k N + 1) → Type*}
    [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    {D : Chain ℝ V E} {J : E 0 →L[ℝ] V 0}
    {L : ∀ j : Fin (stop P.k N), V j.castSucc →L[ℝ] V j.succ}
    {s : Atlas.Resolution} {O : Atlas.Instrument s I}
    {h : Micro F w (O.grid N) Q}

namespace Tuned

variable (e : Tuned h b B)
    (z : Localized D J L (a.ρ^2) C δ I p s N τ H K)
    (S : Sector L J (h.D b) (fun i => w.D i (B i)) (a.u d))

variable [∀ i, CompleteSpace (V i)] [∀ i, CompleteSpace (E i)]

include e in
theorem ready (hd : a.d₀ ≤ d)
    (hn : ∀ j ≤ N, (w.count j : ℝ) ≤ a.N * (a.b^3)^(N-j))
    (hs : ∀ x, h.sign (S.includeInput x) = -S.includeInput x)
    (hr : ∀ i j x, h.read (S.includeInput x) i j = z.A i j x)
    (hk : Response.price C δ * K ≤ A * a.ε)
    (ha : Response.price C δ * K ≤ P.A * a.ε)
    (hu : A*Tuning.size a.ε (a.u d) N 0 ≤ a.r)
    {G : ℝ} (hG : P.C*A^2 + G ≤ a.H) (hm : G ≤ P.M)
    (hD : 0 ≤ a.D)
    (hpair : ∀ i, h.read b (s.pair N i) = h.read b i)
    (hbound : ∀ i j, |h.read b i j| ≤ O.budget)
    (he : Location.coefficient I O.B H C δ K ≤ a.D)
    (hcount : (s.count N:ℝ) ≤ a.N * (a.b^3)^N)
    (ht : ∀ f, p f ≤ 1 → ∃ (y : ∀ i, W i) (Y : W 0),
      w.Z 0 Y = M f ∧
      w.sign 0 (y 0) = -y 0 ∧
      ‖Y-y 0‖ ≤ G * Tuning.size a.ε (a.u d) N 0 ^ 2 ∧
      (∀ j < N, y (j+1) = w.D j 0 (y j)) ∧
      (∀ i ≤ N, ‖y i‖ ≤ (P.C-1) * Tuning.size a.ε (a.u d) N i) ∧
      ∀ i ≤ stop P.k N, S.extend N (z.Y f) i = y i) :
    ∃ x : Sample O N, x.Fits a Q p d τ M := by
  obtain ⟨c⟩ := z.odd.controller
  let x : Sample O N := {
    b := h.read b
    L := z.split.link c (a.u d ^ N)
    pair := hpair
    bound := hbound
    support := by
      intro i j k f hf
      refine z.split.supported c _ _ _ _ _ ?_
      change z.Y (s.cut N j f) = 0
      rw [hf,map_zero]
    reflect := z.split.reflect c z.mirrored _ }
  have hb : 0 ≤ (O.grid N).B := (O.uniform N).symm ▸ O.nonneg
  refine ⟨x,e.fitted z.split c S hd hn hs hr hk ha hu hG hm hD hb
    (O.uniform N).le he hcount ?_⟩
  intro f hf
  simp only [z.total_eq]
  exact ht f hf

end Tuned

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure
end
