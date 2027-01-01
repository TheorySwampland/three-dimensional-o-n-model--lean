module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Moving.Compress

/-! On ordinary words the moving sheet carries a real printed book.
Apply the colour calculation to this book and then restore the marks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Supply

open Network Network.Flow Network.Flow.Slot Filter
open Eliminate (low)
open Letter.Period.Magnetic
open Initial.Normal (Atoms Replaces)
open Mark (Space Book Atom Trace Similar Keeps Balanced Dilates moment view phi Center)
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {F : Frame κ} {u γ Δ σ p d : ℝ} {η : Wide} {o : F.Tables} {k : ℕ}
    {N : Tuning κ} {L : Space ℝ →ₗ[ℝ] ℝ} {b : Book κ} {D : Module.End ℝ (κ → ℝ)}

local notation "x₀" => F.slice o η.width

theorem ordinary_replaces (h : Room F u η γ) (c : Placement F u)
    (s : SpectralWindow o η Δ γ) (hp : F.Paid N F.bound)
    (hr : b.Printed L D F (Network.Flow.value F.cost F.period_pos o η.width))
    (he : F.ends = b.ends) (hd : ∀ y, Mark.gram F L (D y) = y) (hs : Similar L)
    (hi : Mark.Orbit.Invariant b ℝ) (hg : ∀ a, Keeps L a)
    (hb : Balanced L) {r : ℝ} (hdil : Dilates (moment L) F.ratio r)
    (t : Short.Leading (moment L) F.ratio γ (factor o η x₀)⁻¹)
    (hk : 0 < k)
    (hn : ∀ i j, (factor o η x₀)^(2*k) *
      view L (Room.far F k i) (phi ℝ j) = if i = j then 1 else 0)
    (hc : Center L F.ends.unit (F.ends.unit.val ^ (-dimension o η x₀))) :
    Replaces h c o k := by
  refine Atoms.extension fun O hO I i n => ?_
  let z := fun _ : Empty → ℝ => x₀
  have ht : b.Printed L D F (Trace.base.diagram o η z) := by
    have hv : Trace.base.diagram o η z = Network.Flow.value F.cost F.period_pos o η.width := by
      funext w
      change Network.Flow.value F.cost F.period_pos (F.put o η.width x₀) η.width w = _
      rw [F.put_slice]
    rwa [hv]
  obtain ⟨V,hV,hv⟩ := b.socket L D h c hO
  have hw := Mark.local_real h c s (Atom.orbit I) O i hp hb t
    (Book.orbit_color I Trace.base h.fit he hd hs hi hg hn) hc (Book.center b L D h c)
    (Book.probe he hd hdil h c ht hk) hV (Book.link he hd hdil h c ht hO hv)
  rw [Mark.Orbit.project_input]
  exact (Book.read_shrink h hdil ht hO hv analyticAt_const (Atom.orbit I i) n).trans
    (h.real_pairing s hw n)

variable {Q : FieldLaw 2} [FiniteDimensional ℝ (low Q Δ p)]
    (X : Supply κ Q Δ p d u η)

structure Magnetic (σ : ℝ) (k : ℕ) (v : Table.Map X.F.Tone)
    (t : Interpret.Stamp X.h X.m.a X.o v) : Prop where
  similar : Similar t.L
  invariant : Mark.Orbit.Invariant t.b ℝ
  keeps : ∀ a, Keeps t.L a
  balanced : Balanced t.L
  leading : Short.Leading (moment t.L) X.F.ratio (X.F.ratio.val^(Δ+2*σ))
    (factor X.o η v)⁻¹
  positive : 0 < k
  diagonal : ∀ i j, (factor X.o η v)^(2*k) *
    view t.L (Room.far X.F k i) (phi ℝ j) = if i = j then 1 else 0
  center : Center t.L X.F.ends.unit (X.F.ends.unit.val^(-dimension X.o η v))

variable (hd : 3 ≤ d) (h : Gap σ Q Δ d) (ht : Δ+2*σ ≤ 3) (s : Spectrum Q Δ)

include hd ht s in
theorem replaces : ∀ᶠ v in 𝓝 X.base, ∀ t : Interpret.Stamp X.h X.m.a X.o v,
    X.Magnetic σ k v t → ∀ O : Family, Book.Remote X.F O →
    ∀ I, Mark.Orbit.project I = I → ∀ i n,
      X.viewNew v O (Initial.Window.shrink X.h n (I i)) =
        X.viewNew v O (X.compressed v h k i n I) := by
  filter_upwards [X.ordinary_window hd h ht s,X.ordinary_factor hd,X.ordinary_denominator hd h ht]
    with v hw hf hu t hm
  refine X.transfer_at hd v h ht k hu hf (ordinary_replaces (X.lower ht) X.c hw X.valid.paid
    (X.ordinary_print hd v t) t.ends t.dual hm.similar hm.invariant hm.keeps hm.balanced
    t.dilation ?_ hm.positive ?_ ?_)
  · unfold origin at hf; rw [hf]
    exact hm.leading
  · unfold origin at hf; rw [hf]
    exact hm.diagonal
  rw [hw.gauge.height]
  exact hm.center

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Supply
end
