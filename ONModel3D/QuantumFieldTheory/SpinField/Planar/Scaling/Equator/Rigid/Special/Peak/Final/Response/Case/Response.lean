module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Case.Frame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Two estimates in a common frame. One uses the spatial tails of the
connected response, the other compares two sufficiently small apertures. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Critical NonGaussian MeasureTheory Stress.Fixed Real Set Filter
open Equator.Quiet.Profile.Insertion (Frame cut)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Moment.Trial (Resources Length)
open scoped Topology ContDiff

namespace Parameter

variable {ν : Construction.Mesh.Grid.Law} {G : Primitive.Control} {F : Frame} {w : Window}
    {m k j : ℕ} {x y c : Point 2} {J : Site → ℝ} {i : Fin 3}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {q : E → Point 2 → ℝ} {r : E}
    {f g Ω : Point 2 → ℝ} {B D K L M U V H R α β δ e p s t u v d a l ℓ ρ q₀ C η : ℝ}

variable {T : Design F.ν G} {X : Choice T m p C}
  {A N P Q t₀ d₀ : ℝ}

namespace Visit
variable (h : Visit F X w M a q₀ l)
include h

theorem lift (hu : Height w c U (q r)) (hv : Drift F w a (q r) m V)
    (hV : 1 ≤ V) (hD : 1 ≤ D) (hq : ContDiff ℝ ∞ (Function.uncurry q))
    (hj : Jet (shrink w w.L) q r m D) :
    Lift F w a c q r m T.K D X.A U V :=
  ⟨hq,T.optic,X.order F rfl,h.packet.test,h.packet.edge,hD,hV,hu,hj,hv⟩

theorem bound (hu : Height w c U (q r)) (hv : Drift F w a (q r) m V)
    (hV : 1 ≤ V) (hD : 1 ≤ D) (hq : ContDiff ℝ ∞ (Function.uncurry q))
    (hj : Jet (shrink w w.L) q r m D)
    (hR : X.Z ≤ R) (hs : ∀ Z ≥ R, Length F w (q r) M p Z)
    (ht : Ends F w a (q r) L c x R X.E₀ T.α)
    (hJ : Suitable F 1 c J) (i : Fin 3) (hg : Test 1 x g) (hL : 1 ≤ L)
    (hm : k+1 ≤ m) (v : Fin k → E) (hb : ∀ i, ‖v i‖ ≤ 1) :
    |value F w q g J i r v| ≤
      a^2 * amount m X.H D X.A T.K * (U^3*V)^m * arcCost T.n R :=
  (h.lift hu hv hV hD hq hj).bound (h.allowance hR) h.packet h.slow hs ht hJ i hg hL
    X.price X.ordinary hm v hb

theorem compare (hu : Height w c U (q r)) (hv : Drift F w a (q r) m V)
    (hV : 1 ≤ V) (hD : 1 ≤ D) (hq : ContDiff ℝ ∞ (Function.uncurry q))
    (hj : Jet (shrink w w.L) q r m D)
    (hR : X.Z ≤ R) (hs : Length F w (q r) M p R)
    (hw : R⁻¹ ≤ w.a) (hf : 4*w.L ≤ R) (ht : v ∈ Icc w.v w.u) (hl : v^3 ≤ l)
    (hJ : ∀ z, |J z| ≤ 1) (i : Fin 3) (hB : 1 ≤ B) (hg : Test B x g)
    (hm : k+1 ≤ m) (u : Fin k → E) (hb : ∀ i, ‖u i‖ ≤ 1) :
    |value F (Offset.widen w v) q g J i r u - value F w q g J i r u| ≤
      a^2 * amount m X.H D X.A T.K * (U^3*V)^m * (11*R^101*v^(T.Y.σ/4)) := by
  have he := X.resources R hR
  have ht' : v ∈ Ioc (0:ℝ) 1 :=
    ⟨((exp_pos _).trans_le h.packet.range).trans_le (h.packet.aperture.trans ht.1),
      ht.2.trans (h.tiny.trans (T.small.2.trans (by norm_num)))⟩
  have hd := h.lift hu hv hV hD hq hj
  obtain ⟨y,rfl⟩ := signal hg hB
  have h₁ := Shift.arcs (L := 1) h.packet hd.optic h.basic hd.height
    ((Response.Family.joint hq).spatial r) hs (he.costs _ le_rfl)
    (by simpa only [pow_one] using he.mass.bound) hw hf ht ht' hl hJ i x
  have hR' := zero_lt_one.trans_le he.inner.one
  have h₀ := ht'.1
  exact (Shift.price v hd.optic.free h.basic.2.2.1 (frame_bound h.packet) hq y h.packet.slice.size
    (zero_lt_one.trans_le hd.field) hd.edge r J i le_rfl hm X.price hd.cost X.shifted h₁
    (hd.inputs hB hg) u hb).trans (enlarge hm X.price hd.positive hd.rated.1 hd.optic.price.1
      hd.height.size hd.counter (by positivity))

end Visit
end Parameter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
