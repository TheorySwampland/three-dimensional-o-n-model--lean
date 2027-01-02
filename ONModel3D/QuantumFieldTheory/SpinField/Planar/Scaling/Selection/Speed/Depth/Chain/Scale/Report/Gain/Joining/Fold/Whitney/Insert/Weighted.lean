module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Insert.Pulled

/-! Put back the original measured inverse product and the physical cell volume. Both are taken at the chosen common depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Insert

set_option maxHeartbeats 2300000
set_option maxRecDepth 4096

open Critical Filter Reference PowerSeries WordJet Asymptotics
open Meet (PositiveScale BoundedCoeff window depth)
open Meet.Weight (actual Room)
open Meet.Reading (positive Hilbert)
open Meet.Resolvent (Sequence)
open Meet.Trajectory (layer)
open Actual Potential Network
open Selection.Path (origin)
open Selection.Path.Series (Family)
open Selection.Path.Move (Translates)
open Selection.Letter.Packet.Field (Model)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Chain.Scale.Report (layers)
open Lag.Recenter (row Follows Span)
open Lag (marks volume)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical Topology

variable {A X I : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [Fintype I] [FiniteDimensional ℝ X] {m : ℕ} {Q : FieldLaw 2} {Δ : ℝ} {v : Model Q Δ m A}
    {g : Filter ℕ} {w J : ℕ → ℝ} {Z : ℕ → Letters A} {D : Detector A X}
    {κ : ℝ} {hκ : 0 < κ} {r : Route A (Recovery.Letter.Word A m)} {f : ℕ → Update.Layers A}
    {S : ℕ → ℕ} {χ : ∀ s, ℕ → X → Reverse.Row A (S s)}
    {p : Potential.Profile v g w Z D hκ r f S χ} {B : OrthonormalBasis I ℝ X}
    {d : Directions p B} {mark : Fin 2 → A → ℝ} {U : ℤ → Reference.Expansion ℕ A X}
    {R : Selection.Path.Series.Family ℕ X (Sequence (X × Test.Dual A))} {δ : ℕ → X}
    {N : ℕ → ℕ}

variable {σ : Type*} {l : Filter σ} {s j i : σ → ℕ} {y z : σ → X}
    {ι : Type} (F : Flow.Frame ι) {b : ℕ}

local notation "t₀" => fun u => s u - j u
local notation "t₁" => fun u => s u - j u + 1
local notation "s₁" => fun u => s u + 1
local notation "aa" => w ∘ s

def counted (F : Flow.Frame ι) (d : Directions p B)
    (mark : Fin 2 → A → ℝ) (U : ℤ → Reference.Expansion ℕ A X)
    (R : Selection.Path.Series.Family ℕ X (Sequence (X × Test.Dual A)))
    (s j i t : ℕ) (x y : X) (k : Fin F.ends.count) : Direction :=
  C (volume F i j) * (Lag.pull B.toBasis (Lag.Ordinary.argument R s (-(j:ℤ)))
    (raw d mark (marks F i j k) t j) x y *
      Relay.Positive.divisor mark U s (-(j:ℤ)) x (Lag.Panel.distance F i j) ^
      (F.ends.outer k).size)

theorem Data.priced (h : Data d mark U R δ J N) (hs : Span l g w b s j)
    (hm : 1 < width m) (hF : F.period = (width m:ℝ)) (h₀ : F.ends.unit.val ≤ 1)
    (hb : 2 ≤ b) (hj : j = depth w b ∘ s) (hi : ∀ᶠ u in l, 4*i u ≤ j u)
    (hy : ∀ᶠ u in l, ‖y u‖ ≤ w (s u)) (hz : ∀ᶠ u in l, ‖z u‖ ≤ 1)
    (k : Fin F.ends.count) :
    Compared l (w ∘ s)
      (fun u => counted F d mark U R (s u) (j u) (i u) (s u-j u) (δ (s u)+y u) (z u) k)
      (fun u => counted F d mark U R (s u+1) (j u) (i u) (s u-j u+1) (y u) (z u) k) := by
  obtain ⟨P,hP,hP'⟩ := h.room
  have ha := hs.scale h.speed
  have hy' : y =O[l] (w ∘ s) := IsBigO.of_norm_eventuallyLE hy
  have hb' : 1 ≤ b := one_le_two.trans hb
  have hv : Tendsto j l atTop := by rw [hj]; exact (Read.depth_top h.speed hb').comp hs.visit
  have hr : ∀ᶠ u in l, Relay.Positive.Range m (j u) (Lag.Panel.distance F (i u) (j u)) := by
    filter_upwards [hv.eventually (axes F hm hF h₀),hi] with u hu hi
    exact hu _ hi
  have hu := h.compared.compare h.prices h.speed h.small h.shifted hP hP' hs.visit hb' hj hr hy
  have hp := h.pulled F hs hb hj hi hy' hz k
  have he : ∀ᶠ u in l, (j u:ℝ) ≤ ((b+1:ℕ):ℝ) * window (w ∘ s) u := by
    rw [hj]
    simpa only [Nat.cast_add,Nat.cast_one] using! hs.visit.eventually (h.speed.upper_depth b)
  obtain ⟨Q,hQ⟩ := volume_cost (i := i) F ha he
  exact (constant hQ).mul (hp.mul (power hu ha (F.ends.outer k).size) ha) ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Insert
end
