module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost.Display
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost.Lower
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Word.Decode

/-! Translate the calibrated component cost directly to the common polynomial alphabet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost


open Reference Translation.Vacuum Finset
open Spherical.Projection (Canvas)
open Spherical.Projection.Registration (Model)
open Spherical.Projection.Carrier
open Network.Flow (Frame)
open Mixed (Graph)
open Letter.Period.Magnetic (N)
open Acceleration.Scalar
open scoped Classical

variable {κ I J E U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {F : Frame κ} {M : Model F}
    {k : ℕ} {b p H : ℝ}

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {g : Layer V} {h : Layer W} [Fintype h.X] {d' : Canvas h.X}
    {d : Finset g.X → ℕ} {D R B : ℝ} {F₀ : Gas g.Item}
    {r : Fusion.Registration (blocks F₀) (Translation.Vacuum.next F₀ g.G g.S) h.H h.S J}
    {s : r.Sizing id d (D*(5*R)) B} {τ : Type}


namespace Display
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 150000

variable (m : Display M E U h.X k b p H) (hα : s.α = 4*(k:ℝ))
    (hl : ∀ j, s.l j = (r.site j).card)
    (T : g.A ≃ₐ[ℂ] MvPolynomial τ ℂ)
    (i : (Σ _ : J, Hull (Common E)) ↪ τ)
    (hd : d'.live = h.S)
    (q : Lower d' (fun _ => Hull (Common E)) W)

def menu (hα : s.α = 4*(k:ℝ)) (hl : ∀ j, s.l j = (r.site j).card)
    (T : g.A ≃ₐ[ℂ] MvPolynomial τ ℂ) (i : (Σ _ : J, Hull (Common E)) ↪ τ)
    (hd : d'.live = h.S) (q : Lower d' (fun _ => Hull (Common E)) W) :
    Word.Menu d' s (fun _ => Hull (Common E)) (fun _ => Hull (Common E)) where
  τ := τ
  alphabet := T
  embed := i
  live := hd
  π := q.map
  contract := q.bound
  part := m.part r.site
  price t _ _ := by
    rw [hα,funext hl]
    exact m.fee r.site t

end Display

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost
end
