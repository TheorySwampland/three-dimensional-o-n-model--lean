module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Reference.Pinned
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Integral.Distance

/-! Read the two original reference positions at their measured unit before applying any change of scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle

open Network Network.Flow TreeJet Critical Selection.Reference PowerSeries
open Flow.Mark (Book)
open WordJet (Direction)
open Reconcile
open Relay.Layout (Readout)
open Relay.Era (recent)
open Contact (Words marks)
open Magnetic.Word.Geometry (Ready)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {κ A : Type} [Fintype κ] [DecidableEq κ] [Fintype A]
    {b : Book κ} {F : Frame κ} {t : F.Tone} {u : Words t} {q : Sphere}
    {m N J j B n n₀ l k d : ℕ} {v : ℤ} {R ρ r : Spacing} {ε α : ℝ}
    {K : Channel (width m) A} {p : Site}
    (a : Segment F d j J l v)
    (h : Relay.Layout.Context K N J B a.n p R ρ F b ε a.entrance)
    (Q : Model (↥(Relay.Layout.domain m J) → A))
    (f : ℕ → Readout A Direction m N J ρ) (g : ℕ → Readout A ℝ m N J ρ)

open Density.Graph
open Survey (Index)


open Lag.Puncture
open Middle.Reference (anchor pair ends)
open QFTInfra.Foundation (Point)
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {V : ℤ → Selection.Reference.Expansion ℕ A W} {s g₁ : ℕ}
    {lab : Fin 2 → A → ℝ} {hb : Baseline V s (-(j:ℤ))} {x : W}
    {z : Site} {y : Point 2} {d₀ : ℕ} {i : Fin 2} {T : Finset Signal.Mark}
    {X : Direction} {E : ℝ} {U : ℕ → κ → ℕ → ℝ}
    {τ : Spacing}

local notation "S₀" => Layout.domain m J
local notation "c₀" => anchor t j z
local notation "q₁" => (c₀+y,F.tone v)
local notation "M₁" => Density.Graph.Measure.pinned K g₁ lab hb S₀ x p T
local notation "V₁" => Limb.joint b t (c₀+y) a.entrance (a.n-1) j (Endpoint.measured h f) M₁
local notation "L₁" => Limb.reader Q V₁
local notation "X₁" => pair c₀ τ τ i

theorem Segment.original_pair (he : F.ends = b.ends) (hm : 1 ≤ l)
    (hr : ⌊τ.val/(Signal.step F j).val⌋₊ = d₀)
    (hT : ends z d₀ d₀ i ⊆ T)
    (hz : z ∈ S₀) (hp : z+Survey.axis d₀ ∈ S₀)
    (h₀ : 4*F.period^v ≤ QFTInfra.Foundation.radius y)
    (h₁ : 4*F.period^v ≤ QFTInfra.Foundation.radius (y-Tile.axis τ.val))
    (ha : ∀ o ≤ k, |coeff o (C ((F.period^j)^3)*X) -
      ((F.period^v)^3)⁻¹ * recent (arm (h.system Q f g) B (remove Q
        (Oriented.product lab V s j x (z,d₀,i) (z+Survey.axis d₀) hz hp)) a.n) U l o| ≤ E) :
    ∀ o ≤ k, |coeff o (C ((F.period^j)^3)*X) -
      ((F.period^v)^3)⁻¹ * recent
        (fun l₁ c w => coeff w (L₁ (X₁ * Limb.current b F L₁ q₁ l₁ c))) U l o| ≤ E := by
  have hδ : 4*(Signal.step F j * Layout.level F.ratio a.entrance (a.n-1)).val <
      4*F.period^v := by
    rw [a.smaller (ρ₀ := F.tone v) rfl hm]
    exact Integral.small_radius F v
  have hpin : Limb.place V₁ X₁ =
      Oriented.product lab V s j x (z,d₀,i) (z+Survey.axis d₀) hz hp :=
    Middle.Reference.pinned K g₁ lab hb x p (Endpoint.measured h f)
      (hδ.trans_le h₀) (hδ.trans_le h₁) hr hr hT hz hp
  have hv := Limb.extend_matching F b (c₀+y) (Signal.step F j) a.entrance (a.n-1)
    (Endpoint.measured h f) (M₁ ∘ Limb.lattice (Signal.step F j) (Limb.origin t))
  have hs := Limb.mounted_to (q := q₁) (V := V₁) h Q f g he
    (a.signed (ρ₀ := F.tone v) rfl) hv (by omega)
  intro o ho
  have hr₁ := hs.recent he a.keep X₁ U o
  rw [h.plan.ratio,hpin,show (h.system Q f g).law = Q from rfl] at hr₁
  rw [← hr₁]
  exact ha o ho

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle
end
