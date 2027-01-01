module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Word.Slot

/-! A prescribed family of multilinear registration maps can be read from one additive map per parent support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Word


open Finset MvPolynomial
open scoped Classical

variable {I τ : Type} {G : I → Type} [∀ i, NormedAddCommGroup (G i)]
    [∀ i, NormedSpace ℂ (G i)]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (e : (Σ i, G i) ↪ τ)

variable {Y : Type} {H : Finset Y → Type} [∀ j, NormedAddCommGroup (H j)]
    [∀ j, NormedSpace ℂ (H j)] (site : I → Finset Y)
    (p : ∀ t : Finset I, ContinuousMultilinearMap ℂ (fun j : t => G j.val)
      (H (t.biUnion site)))

def packet (s : Finset Y) : MvPolynomial τ ℂ →+ H s :=
  (extract e (fun t x => if h : t.biUnion site = s then cast (congrArg H h) (p t x) else 0)).toAddMonoidHom

theorem packet_prod (s : Finset I) (v : ∀ i, G i) :
    packet e site p (s.biUnion site) (∏ i ∈ s, slot e i (v i)) =
      p s (fun i => v i.val) := by
  let f := fun (t : Finset I) (x : ∀ i : t, G i.val) =>
    if h : t.biUnion site = s.biUnion site then cast (congrArg H h) (p t x) else (0 : H (s.biUnion site))
  have hf : f s = ⇑(p s) := by funext x; simp [f]
  change extract e f _ = _
  rw [extract_slot e f s v (by rw [hf]; exact fun _ i hi => (p s).map_coord_zero i hi),hf]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Word
end
