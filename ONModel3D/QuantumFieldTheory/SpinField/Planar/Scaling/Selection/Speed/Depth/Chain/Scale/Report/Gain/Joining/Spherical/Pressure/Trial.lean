module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Response

/-! All estimates on one mesh follow from the reference target,
the scaled response and the unscaled background. -/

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
    {n : ℕ} {W₀ : Observation.Grid n I} {t : Fin n → Fin n → ℝ}
    {h : Micro F w W₀ Q}

namespace Tuned

variable (e : Tuned h b B)
    (q : Location D J L (a.ρ^2) C δ I p t H K)
    (c : Controller D J L (a.ρ^2) C δ)
    (S : Sector L J (h.D b) (fun i => w.D i (B i)) (a.u d))

variable [∀ i, CompleteSpace (V i)] [∀ i, CompleteSpace (E i)]

include e in
theorem fitted (hd : a.d₀ ≤ d)
    (hn : ∀ j ≤ N, (w.count j : ℝ) ≤ a.N * (a.b^3)^(N-j))
    (hs : ∀ x, h.sign (S.includeInput x) = -S.includeInput x)
    (hr : ∀ i j x, h.read (S.includeInput x) i j = q.A i j x)
    (hk : Response.price C δ * K ≤ A * a.ε)
    (ha : Response.price C δ * K ≤ P.A * a.ε)
    (hu : A*Tuning.size a.ε (a.u d) N 0 ≤ a.r)
    {G : ℝ} (hG : P.C*A^2 + G ≤ a.H) (hm : G ≤ P.M)

    (hD : 0 ≤ a.D)
    {G₀ : ℝ} (hb : 0 ≤ W₀.B) (hw : W₀.B ≤ G₀)
    (he : Location.coefficient I G₀ H C δ K ≤ a.D)
    (hcount : (n:ℝ) ≤ a.N * (a.b^3)^N)
    (ht : ∀ f, p f ≤ 1 → ∃ (y : ∀ i, W i) (Y : W 0),
      w.Z 0 Y = M f ∧
      w.sign 0 (y 0) = -y 0 ∧
      ‖Y-y 0‖ ≤ G * Tuning.size a.ε (a.u d) N 0 ^ 2 ∧
      (∀ j < N, y (j+1) = w.D j 0 (y j)) ∧
      (∀ i ≤ N, ‖y i‖ ≤ (P.C-1) * Tuning.size a.ε (a.u d) N i) ∧
      ∀ i ≤ stop P.k N, S.extend N (∑ j, q.Y j f) i = y i) :
    Fitted a W₀ Q p d M N t (h.read b) (q.link c (a.u d ^ N)) := by
  refine ⟨hcount,q.window_bound W₀ c hd hD hb hw he,fun f hf => ?_⟩
  obtain ⟨y,Y,hz,ho,h₀,hY,hy,hx⟩ := ht f hf
  rw [← hz]
  exact e.compare q c S hd hn hs hr hk ha hu hG hm hf ho h₀ hY hy hx

end Tuned

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure
end
