module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Route.Background
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Route.Fits
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Route.Compare

/-! Compare the odd response on the actual finite prefix with its
unperturbed trajectory, preserving the same neutral background. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Route

open Reference Reference.Tuning Reference.Boundary Reference.Locality
open Spherical.Projection (System)
open Filter
open Reference.Intermediate (stop)
open scoped Topology Classical

variable {N : ℕ} {a : Schedule} {P : Prefix a}
    {W : ℕ → Type} [∀ i, NormedAddCommGroup (W i)] [∀ i, NormedSpace ℝ (W i)]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {w : Tower W N a.r P.C a.L}
    {I : Type} [Fintype I] {χ : Atlas.Resolution} {O : Atlas.Instrument χ I}
    {Q : FieldLaw 2} {h : Micro F w (O.grid N) Q}
    {C K s δ e d α ε : ℝ}
    {J : F →L[ℝ] W 0} {b : F} {B : ∀ i, W i}

set_option maxHeartbeats 540000
set_option synthInstance.maxHeartbeats 140000

variable {t : Reflection h} {H M τ : ℝ} {p : Seminorm ℝ (SpinTest 2)}
    {A : Fin (χ.count N) → F ≃L[ℝ] F} {T : Fin (χ.count N) → ∀ i, W i ≃L[ℝ] W i}

variable {L D : ℝ} {polynomial : SpinTest 2 → ℝ}

theorem magnetic
    (q : MagneticLift h t J (stop P.k N) C (e/2) (a.u d) H τ A T)
    (r : Base h t b B s) (y : Field h t)
    (m : Response.Margin C K a.r (a.ρ^2) s δ e)
    (hK : P.C ≤ K) (hu : ‖a.u d‖ ≤ 1) (hδ : ‖a.u d‖ * D ≤ K)
    (h₀ : ‖h.D 0-J‖ ≤ e/2)
    (hs : ∀ z x, ‖T z 0 ((h.D b-J) x)‖ ≤ (K*s+e/2) * ‖A z x‖)
    (ht : ∀ z (j : Fin (stop P.k N)) (v : W j.val),
      ‖T z (j.val+1) ((w.D j.val (B j.val) - w.D j.val 0) v)‖ ≤
      D * ‖B j.val‖ * ‖T z j.val v‖)
    (hα : 0 < a.u d) (hm : 0 ≤ M)
    (hY : ∀ f, p f ≤ 1 → ∀ i ≤ N, ‖y.flow i f‖ ≤ M * (a.u d)^(N-i))
    (hT : ∀ j f, p f ≤ 1 → ∀ i : Fin (stop P.k N+1),
      ‖T j i.val (y.flow i.val (χ.cut N j f))‖ ≤ M * (a.u d)^(N-i.val))
    (hd : a.d₀ ≤ d)
    (hn : ∀ j ≤ N, (w.count j : ℝ) ≤ a.N * (a.b^3)^(N-j))
    (hk : Response.price C δ * M ≤ L * a.ε)
    (ha : L ≤ P.A)
    (hv : L*size a.ε (a.u d) N 0 ≤ a.r)
    (hG : P.C*L^2 + 0 ≤ a.H) (hM : 0 ≤ P.M) (hD : 0 ≤ a.D)
    (hpair : ∀ i, h.read b (χ.pair N i) = h.read b i)
    (hbound : ∀ i j, |h.read b i j| ≤ O.budget)
    (he : Location.coefficient I O.B H C δ M ≤ a.D)
    (hcount : (χ.count N:ℝ) ≤ a.N * (a.b^3)^N)
    (hz : ∀ f, p f ≤ 1 → w.Z 0 (y.flow 0 f) = polynomial f)
    (hsmall : M ≤ (P.C-1)*a.ε) :
    ∃ x : Sample O N, x.Fits a Q p d τ polynomial ∧ x.b = h.read b := by
  obtain ⟨V,_,_,_,E,_,_,_,G,W,u,r₁,c,j,hw,l,hl⟩ := q
  have hpert := W.perturb r hw c hK hu hδ h₀ j hs ht
  refine W.fits r y l hw r₁ hpert m hα hm hY ?_ hd hn hk ha hv hG hM hD hpair
    hbound he hcount hz hsmall
  rw [hl]
  exact hT

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Route
end
