module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Channel.Via
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Channel.Code.Redraw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Redraw.Density

/-! The two one-sided redraw errors control the joint classical law.
The quantum approximation is measured under the joint law itself. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Label

open Matrix Redraw Channel

variable {U V K L I J : Type} [Fintype U] [Fintype V] [Fintype K] [Fintype L]
    [Fintype I] [Fintype J] [DecidableEq K] [DecidableEq L]
    [DecidableEq U] [DecidableEq V] [DecidableEq I] [DecidableEq J]

def ringError (a : U → K) (b : V → L) (p : U × V → ℝ) :=
  (∑ x, |p x - redrawLeft a (fun u => ∑ v, p (u,v)) p x|) +
    ∑ x, |p x - redrawRight b (fun v => ∑ u, p (u,v)) p x|

theorem ring [Nonempty U] [Nonempty V] (a : U → K) (b : V → L)
    {p : U × V → ℝ} (hp : ∀ x, 0 ≤ p x)
    {H : U × V → Matrix (I × J) (I × J) ℝ}
    (hH : ∀ x, (H x).PosSemidef) (ht : ∀ x, (H x).trace = 1)
    (G : K × L → Matrix (I × J) (I × J) ℝ) {d ε : ℝ}
    (hc : ringError a b p ≤ d)
    (he : (∑ x, p x * ∑ i, ∑ j, |H x i j - G (Prod.map a b x) i j|) ≤ ε) :
    let τ := block fun x => p x • H x
    Via (I × K) (J × L) (2*ε + 2*d) τ τ := by
  let u (x : U) := ∑ y, p (x,y)
  let v (y : V) := ∑ x, p (x,y)
  let r (x : U × V) := p x / (u x.1 * v x.2)
  have hu (x) : 0 ≤ u x := Finset.sum_nonneg fun _ _ => hp _
  have hv (y) : 0 ≤ v y := Finset.sum_nonneg fun _ _ => hp _
  have hr (x) : p x = u x.1 * v x.2 * r x := factor_ratio hp (fun _ => rfl) (fun _ => rfl) x
  let g := mean (Prod.map a b) (fun y => u y.1 * v y.2) r
  have hh := (density_error a b hu hv hr).trans hc
  obtain ⟨ea,eb,da,db,henc,hdec⟩ :=
    redraw_channels a b hp hu hv hr hH ht (Classical.arbitrary U) (Classical.arbitrary V) G g
  refine ⟨ea,eb,da,db,?_⟩
  rw [henc]
  exact hdec.mono (add_le_add (mul_le_mul_of_nonneg_left he zero_le_two)
    (mul_le_mul_of_nonneg_left hh zero_le_two))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Label
end
