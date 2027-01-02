module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Mirror.Both
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Mirror.Priced
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Mirror.Assemble

/-! Identify the actual double trial with the simultaneous evaluation of the same unmarked microscopic table on both retained charts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Mirror

open Finset MeasureTheory Critical Reference Network Network.Flow
open Recovery.Layer.Match
open Equator.Rigid (normalizedLaw)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Letter.Period.Magnetic.Placement (Layout)
open Letter.Period.Magnetic.Report (Step)
open Letter.Period.Magnetic.Initial.Window (View)
open Letter.Period.Magnetic.Initial (reader_moments)
open Letter.Packet.Field (rebase)
open Letter.Packet.Field.Symmetry (Covariant)
open Letter.Packet.Sensor (step Approaches)
open Uniqueness.Rank.Radial.Wall.Read (gain)
open Network.Flow.Slot (Mass)
open Recovery.Letter.Restart.Symmetry (Group3)
open Occupied.Exterior (Admits)
open scoped Classical

variable {Q : FieldLaw 2} {Δ : ℝ} {m N R : ℕ} {v : Site}
    {κ A Θ : Type} [Fintype A] [Fintype Θ] {F : Frame κ}
    {σ u q b B : ℝ} {θ : Wide} {hA : 1 ≤ F.protect} {hu : u < 1/2}
    {o : F.Tables} (S : Letter.Period.Magnetic.Report.Step F u Δ σ m A Θ)
    {K : Channel (width m) A} (ρ : Group3 →* Equiv.Perm A)
    {g : Letter.Period.Magnetic.Initial.Layout F u q}
    {Y : A → Mass F u} {X : Table.Map F.Tone → A → Mass F u}
    {c : Spacing} {U T : Reader A}
    {n : ℕ} {L : Layout F u b n} {w : Fin n → Field 2 → Field 2}
    {f z : (Probe → ℝ) → ℝ}
local notation "P₀" => Letter.Period.Magnetic.Initial.Orbit.project (F := F) (u := u) ρ
local notation "μ₀" => normalizedLaw Q
local notation "H₀" => record Δ m R v N
local notation "J₀" => pair (normalizedLaw Q) Δ m R v N

variable (hc : Meet.Mixing.Interior K) (hk : S.weights.Realizes K S.mark S.r)
    (ht : S.η = θ) (hw : Letter.Period.Magnetic.Initial.Admissible F θ Δ)
    (ha : Precision.Visit.Advances S θ hA hu o K (Letter.Period.Magnetic.Initial.Orbit.project (F := F) (u := u) ρ))
    (hX : S.Branch (Letter.Period.Magnetic.Initial.Orbit.project (F := F) (u := u) ρ) ((Letter.Period.Magnetic.Initial.Orbit.project (F := F) (u := u) ρ) Y) X)
    (hQ : Stress.ConformalLaw Q Δ) (hP : Sphere.Positive Q Δ) (hg : 0 < gain Q)
    (hr : Letter.Period.Magnetic.Initial.Represents g θ Δ Y (rebase Q c U))
    (hcov : Covariant ρ (rebase Q c U))
    (hm : FirstZero.RegularLaw (normalizedLaw Q))
    (hT : ∃ W, T = rebase Q c W ∧
      Approaches (Q.map fun ω => c.val • ω) (fun n => (step Δ K)^[n] U) W)

open Precision.Chart.Child (word indices)
open Precision.Visit (chartLayout dilation flatten_word)
open Recovery.Letter (Word)
open Translation.Placement (Index Decoder tests)
open Recovery.Smooth.Exterior.Ball (values)
open Experiment.Reading (groupedReader)
variable {V : Finset Site} {K₀ : ℕ} (ℓ : ℕ) (hV : V ⊆ box N)
    (hd : (Recovery.Letter.Bump.mesh N).val ≤ (Slot.scale F ℓ).val)
    (hp : ∃ p : ℤ, (Recovery.Letter.Bump.mesh N).val = F.period^p)
    (hb : ∀ x : ↥V, ‖Letter.Period.Magnetic.Report.center (m := N)
        ⟨x.val,hV x.property⟩‖ + (Recovery.Letter.Bump.mesh N).val / 2 ≤ b)
    (hs : (Slot.scale F ℓ).val/2 < 1/2)
    (h₀ : ∀ x ∈ V, x-v ∉ box (Square.erase K₀ (m+R+1))) (hk₀ : 2 ≤ K₀)
    (G : Letter.Period.Magnetic.Report.Grading F m) (a : Decoder Index (Word A m))
    (ha₀ : ∀ ω, a.law (values tests ω) = (groupedReader T Δ m).law ω)

local notation "D₀" => district m R v N K₀
local notation "B₀" => Subtype.val (dilation F ℓ N)
local notation "M₀" => chartLayout ℓ hV hd hp hb
local notation "O₀" => pack ℓ θ hA hs M₀
local notation "Ψ₀" => Mass F b →L[ℝ] Mass F b →L[ℝ] ℝ

include hc hk ht hw ha hX hQ hP hg hr hcov hm hT h₀ ha₀

set_option maxHeartbeats 1600000 in
theorem measured (ψ : Ψ₀) (t : Site → Word A m → ℝ) (hq : q ≤ u)
    (h₁ : ∀ z, Occupied.Exterior.Admits D₀ B₀ θ o hA hu (ψ.flip z))
    (h₂ : ∀ z, Occupied.Exterior.Admits D₀ B₀ θ o hA hu (ψ z))
    (he : ∀ {k j : ℕ} (M : Layout F u b k) (H : Layout F u b j)
      (hM : Occupied.Exterior.Inside D₀ B₀ M) (hH : Occupied.Exterior.Inside D₀ B₀ H)
      (p : Fin k → Letter.Period.Magnetic.Initial.Polynomial q)
      (d : Fin j → Letter.Period.Magnetic.Initial.Polynomial q),
        ψ (M.product θ hA hu (fun i => (p i).mass g hw))
          (H.product θ hA hu (fun i => (d i).mass g hw)) =
            J₀ (polynomial Δ (unpack hk₀ hM) hq p) (polynomial Δ (unpack hk₀ hH) hq d)) :
    ψ (O₀ (fun i => mixture (Precision.Chart.Child.word ℓ G hu hA θ (X S.op.base)) t i.val)) (O₀ (fun i => mixture (Precision.Chart.Child.word ℓ G hu hA θ (X S.op.base)) t i.val)) =
      Occupied.Window.paired a (μ₀) Δ R v hk₀ V t := by
  refine priced hk₀ a t O₀ (Precision.Chart.Child.word ℓ G hu hA θ (X S.op.base)) ψ hQ N ?_
  intro x y
  rw [assembled_pair ℓ θ hA hs M₀ G hu (X S.op.base) h₁ h₂ x y]
  have hM := retained_children ℓ hV hd hp hb h₀ hu G
  have hv := field_view (μ := normalizedLaw Q) ℓ hV hd hp hb hu G (Sphere.conformal_map hQ _)
  refine both (ψ := ψ) S ρ hc hk ht hw ha hX hQ hP hg hr hcov hm hT hk₀ hM hv hq
    (flatten_word (Precision.Visit.panel x)) (flatten_word (Precision.Visit.panel y))
    (measurable_pattern hk₀ a x Δ) (measurable_pattern hk₀ a y Δ)
    (pattern_record h₀ hk₀ a x ha₀ N) (pattern_record h₀ hk₀ a y ha₀ N) ?_ (h₂ _) he
  exact fun _ _ _ => h₁ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Mirror
end
