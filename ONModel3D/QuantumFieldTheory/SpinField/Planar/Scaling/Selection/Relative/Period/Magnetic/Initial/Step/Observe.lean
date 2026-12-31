module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Window.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Window.Child

/-! Detect a single initial reader or an entire uncompressed row at
any power of the short period. In either case the contracted graph
is paired with the same compact exterior test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Step

open MeasureTheory Network Network.Flow Critical
open Slot (Room Mass Local scale)
open Reference (Reader)
open Letter.Packet.Sensor (D)
open Letter.Packet.Field (child)
open Mark (Book Space)
open Initial.Window (observer shrink)
open Packing (Grid)
open scoped Classical

variable {κ A : Type} [Fintype A] [Fintype κ] {F : Network.Flow.Frame κ}
    {u q d γ : ℝ} {g : Layout F u q} {η : Wide} {o : F.Tables}
    {J : Space ℝ →ₗ[ℝ] ℝ} {b : Book κ} {D₀ : Module.End ℝ (κ → ℝ)}
    {K : Critical.Interaction.Kernel 2} {L : Table.Map (Local F u)}
    {Y : A → Mass F u} {T : Reader A} {μ : FieldLaw 2}
    {B m : ℕ} {ψ : RealTest} {i : Fin 2}

structure Observation (h : Room F u η γ) (o : F.Tables) (g : Layout F u q)
    (μ : FieldLaw 2) (d : ℝ) (B : ℕ) (i : Fin 2) (ψ : RealTest)
    (L : Table.Map (Local F u)) : Prop where
  agreement : ∃ (J : Space ℝ →ₗ[ℝ] ℝ) (b : Book κ) (D₀ : Module.End ℝ (κ → ℝ))
    (K : Critical.Interaction.Kernel 2), Mark.Agrees J K d ∧
      b.Printed J D₀ F (Network.Flow.value F.cost F.period_pos o η.width) ∧
      Mobius.Table.Symmetric K ∧ RepresentsCompactMoments μ K
  admissible : Admissible F η d
  regular : FirstZero.RegularLaw μ
  conformal : Stress.ConformalLaw μ d
  odd : _root_.Odd B
  ratio : F.ratio.val = B
  support : HasCompactSupport ⇑ψ
  far : ∀ y ∈ tsupport ⇑ψ, 1 + F.protect < ‖y‖
  probe : Probe h.fit.one h.upper η i o (F.slice o η.width) ψ L

namespace Observation

variable {h : Room F u η γ} (s : Observation h o g μ d B i ψ L)
include s

theorem one (hr : Represents g η d Y T) (n : ℕ) (a : A) :
    N.eval _ (shrink h n (Y a)) L =
      ∫ ω, (T.law (D d ((B^n-1)/2) ω)).mass a * ω (componentTest i ψ) ∂μ.toMeasure := by
  obtain ⟨J,b,D₀,K,ha,ht,hs,hp⟩ := s.agreement
  have hf : Separate (n := 1) (fun X => N.eval _ (shrink h n (X 0)) L) := by
    intro x j
    rw [show j = 0 from Subsingleton.elim ..]
    simp only [Function.update_self]
    exact Window.shrink_tested h n L
  have he := Window.magnetic s.admissible hr s.regular hs hp (fun _ => s.support)
    hf (Window.on_single h ha ht s.far s.probe g n)
    (fun _ => Window.dilation s.conformal s.odd s.ratio n) (fun _ => a)
  simpa only [Fin.prod_univ_one,Window.observer_value] using he

theorem row (hr : Represents g η d Y T) (n : ℕ) {l : ℕ}
    (S : Placement.Layout F u u l) (j : Fin l → Grid m)
    (hc : ∀ t, S.center t = Report.center (j t))
    (hd : ∀ t, S.scale t = Recovery.Letter.Bump.mesh m)
    (a : Fin l → A) :
    N.eval _ (shrink h n (S.product η h.fit.one h.upper (fun r => Y (a r)))) L =
      ∫ ω, (∏ r, (T.law (child d m (D d ((B^n-1)/2) ω) (j r).val)).mass (a r)) *
        ω (componentTest i ψ) ∂μ.toMeasure := by
  obtain ⟨J,b,D₀,K,ha,ht,hs,hp⟩ := s.agreement
  let v := fun r ω => child d m (D d ((B^n-1)/2) ω) (j r).val
  have hv (r) : Window.View μ d (scale F n * S.scale r) ((scale F n).val • S.center r)
      (v r) := by
    rw [hc,hd]
    exact Window.cell s.conformal s.odd s.ratio n _
  have he := Window.magnetic (b := observer i ψ) (f := fun X => N.eval _ (shrink h n (S.product η h.fit.one h.upper X)) L) s.admissible hr s.regular hs hp (fun _ => s.support)
    (Window.shrink_product h n S L) (Window.on_layout h ha ht s.far s.probe g S n) hv a
  simpa only [Window.observer_value] using he

end Observation
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Step
end
