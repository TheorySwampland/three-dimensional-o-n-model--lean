module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Color
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Reference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Orbit.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Dual

/-! The same replacement over the real law uses the inverse of the physical Gram matrix and the actual reference diagram. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book

open Letter.Period.Magnetic Slot
open Critical.Interaction (Kernel)
open Mobius.Table (Kit)
open scoped Classical

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {F : Frame κ} {u γ Δ : ℝ} {η : Wide} {o : F.Tables} {k : ℕ} {O : Family}
    {N : Tuning κ} {K : Kernel 2} {kit : Kit κ} {L : Space ℝ →ₗ[ℝ] ℝ} {b : Book κ}
    {f : (κ → ℝ) →L[ℝ] Stress.Insertion.Radial.Space (Stress.magneticExtension K) Δ}
    {g : Stress.Insertion.Radial.Space (Stress.magneticExtension K) Δ →L[ℝ] κ → ℝ}
    {D : (κ → ℝ) →L[ℝ] κ → ℝ}
local notation "x₀" => F.slice o η.width
local notation "basePoint" => (fun _ : Empty → ℝ => x₀)

set_option maxHeartbeats 1300000 in
theorem real_orbit (h : Room F u η γ) (p : Placement F u)
    (s : SpectralWindow o η Δ γ)
    (ha : Realization F N K Δ kit f g D) (hd : (g.comp f).comp D = 1)
    (ho : Steady F.cost F.period_pos o (reference K Δ kit F.protect F.ratio.val))
    (he : F.ends = b.ends) (hL : Agrees L K Δ) (hs : Similar L)
    (hi : Orbit.Invariant b ℝ) (hg : ∀ a, Keeps L a)
    (hb : Balanced L) {r : ℝ} (hdil : Dilates (moment L) F.ratio r)
    (t : Short.Leading (moment L) F.ratio γ (factor o η x₀)⁻¹)
    (hk : 0 < k)
    (hn : ∀ i j, (factor o η x₀)^(2*k) *
      view L (Room.far F k i) (phi ℝ j) = if i = j then 1 else 0)
    (hc : Center L F.ends.unit (F.ends.unit.val ^ (-dimension o η x₀)))
    (hO : Remote F O) (I : Fin 2 → Atom Empty F u) (c : Fin 2) (n : ℕ) :
    (Atom.orbit I c).shrunken o η basePoint O n 0 =
      observe h o basePoint O 0
        (h.replacement p o k n c x₀ (Orbit.project (fun i => (I i).input η 0))) := by
  have hA := hL.real_dual ha hd
  have hr : b.Printed L D.toLinearMap F (Trace.base.diagram o η basePoint) := by
    have hv : Trace.base.diagram o η basePoint = reference K Δ kit F.protect F.ratio.val := by
      funext w
      change value F.cost F.period_pos (F.put o η.width x₀) η.width w = _
      rw [F.put_slice,ho η]
    rw [hv]
    exact printed_reference ha.fit he ha.prints ha.linear.dual hL hs
  obtain ⟨V,hV,hv⟩ := b.socket L D.toLinearMap h p hO
  have hw := local_real h p s (Atom.orbit I) O c ha.paid hb t
    (orbit_color I Trace.base h.fit he hA hs hi hg hn) hc (center b L D.toLinearMap h p)
    (probe he hA hdil h p hr hk) hV (link he hA hdil h p hr hO hv)
  rw [Orbit.project_input]
  exact (read_shrink h hdil hr hO hv analyticAt_const (Atom.orbit I c) n).trans
    (h.real_pairing s hw n)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book
end
