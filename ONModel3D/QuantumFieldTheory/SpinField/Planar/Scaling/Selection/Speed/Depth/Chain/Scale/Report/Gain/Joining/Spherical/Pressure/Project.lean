module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Weighted
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Localized

/-! Use the projected low modes with their actual cell coordinates.
No weighted estimate on an unrestricted inverse is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure

open Reference Reference.Boundary Reference.Locality
open Spherical.Projection (System)
open scoped Topology Classical

variable {m : ℕ} {X : Fin (m+1) → Type*} [∀ i, Fintype (X i)]
    {V : Fin (m+1) → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ρ C K r s δ e : ℝ}
    {G : System V X E Z C} {J : (X 0 → E) →L[ℝ] V 0}
    {L : ∀ j : Fin m, V j.castSucc →L[ℝ] V j.succ}

open Critical
open Letter.Packet.Field.Plane (mirrorTest)

variable {I : Type} {g : Atlas.Resolution} {N : ℕ} {τ H M : ℝ}
    {p : Seminorm ℝ (SpinTest 2)}

def project (h : Perturb G J L ρ K s e) (k : Response.Margin C K r ρ s δ e)
    (a : G.Action)
    (Y : SpinTest 2 →L[ℝ] (∀ i, V i))
    (A : Fin (g.count N) → I → (X 0 → E) →L[ℝ] ℝ)
    (hy : ∀ f (i : Fin m), Y f i.succ = G.A i (Y f i.castSucc))
    (hn : ∀ f, p f ≤ 1 → ‖Y f‖ ≤ M)
    (ha : ∀ i b, ‖A i b‖ ≤ H)
    (w : Fin (g.count N) → Z)
    (hp : ∀ j f, p f ≤ 1 → ‖fun l => G.P (w j) l (Y (g.cut N j f) l)‖ ≤ M)
    (x : Fin (g.count N) → X 0) (hr : ∀ i j, G.r (w j) 0 (x i) = shift g τ N i j)
    (hw : ∀ i b, ∃ B : E →L[ℝ] ℝ, ∀ y : X 0 → E, A i b y = B (y (x i)))
    (hj : ∀ y, a.high 0 (J y) = J (a.low 0 y))
    (hl : ∀ (j : Fin m) y, a.high j.succ (L j y) = L j (a.high j.castSucc y))
    (ht : ∀ f i, a.high i (Y f i) = Y (mirrorTest f) i)
    (hd : ∀ i b y, A (g.pair N i) b (a.low 0 y) = A i b y) :
    Localized a.balanced.chain J L ρ C δ I p g N τ H M where
  odd := (h.balance a).odd k
  Y := Y
  A := A
  transfer := hy
  total := hn
  charge := ha
  window := by
    intro j
    refine ⟨G.P (w j),G.W (w j),(h.balance a).window k (w j),hp j,?_⟩
    intro i b y
    obtain ⟨B,hB⟩ := hw i b
    rw [hB,hB]
    change B (Real.exp (G.r (w j) 0 (x i)) • y (x i)) = _
    rw [map_smul,hr]
  mirror := a.transport
  input := hj
  layer := hl
  target f := funext (ht f)
  read := hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure
end
