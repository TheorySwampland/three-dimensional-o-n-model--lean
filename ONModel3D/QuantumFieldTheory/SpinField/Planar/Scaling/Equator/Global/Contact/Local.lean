module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Shoulder.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Move.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Chain.Definition

/-! The same estimate for a test in any of the three frames used on
one wing. The terminal frame exchanges the horizontal and vertical
coordinates. The lower frame reverses the sign of the height. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact

open Set MeasureTheory Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot
open Rim.Move (Pull)

variable {S : Finset Sweep.Site → ℝ} {M α p₀ C p w L : ℝ}
    {X B Y : Set ℂ} {φ : ℂ → ℂ} {c : ℂ} {f : ℝ → ℝ}

def Local (S : Finset Sweep.Site → ℝ) (α p₀ C : ℝ) : Prop :=
  ∀ {c : ℂ} {w L p : ℝ} {f : ℝ → ℝ} {A X : Set ℂ},
    p ∈ Ioc (0:ℝ) p₀ → Shoulder.Frame .curved 10000 (1/2048) c w L f →
    Shoulder.Cut f A → Shoulder.Test (1/2048) p c w L f X →
    Shoulder.fee S (Shoulder.box c w (2*L)) X A ≤ C*p^α

theorem local_of (h : Shoulder.Estimate S .curved α) :
    ∃ p₀ C : ℝ, 0 < p₀ ∧ 0 ≤ C ∧ Local S α p₀ C :=
  h 10000 (1/2048) (by norm_num) (by constructor <;> norm_num)

theorem rotated (h : Pull S φ) (hx : Sweep.Window X) (hb : Sweep.Window B)
    (hy : Sweep.Window Y) :
    charge S X B Y = charge S (φ ⁻¹' X) (φ ⁻¹' B) (φ ⁻¹' Y) := by
  rw [charge_eq S hx hb hy,
    charge_eq S (h.bounded hx) (h.bounded hb) (h.bounded hy)]
  simp only [← preimage_union]
  rw [h.mean (hx.union hb),h.mean (hb.union hy),h.mean hb,h.mean ((hx.union hb).union hy)]

theorem local_bound (hs : Submodular S) (he : ExteriorMonotone S)
    (hl : Local S α p₀ C) (hp : p ∈ Ioc (0:ℝ) p₀)
    (frame : Shoulder.Frame .curved 10000 (1/2048) c w L f)
    (hm : Measurable f) (hφ : Pull S φ)
    (hx : Sweep.Window X) (hb : Sweep.Window B) (hy : Sweep.Window Y)
    (hbx : Disjoint B X) (hxy : Disjoint X Y)
    (hwin : ∀ z : ℂ, φ z ∈ X →
      |z.re-c.re| ≤ w - 2*(1/2048)*L ∧ |z.im - f z.re| ≤ p*L)
    (hcut : ∀ z ∈ Shoulder.box c w (2*L), φ z ∈ B ↔ z.im < f z.re)
    (hfar : ∀ z ∈ Shoulder.box c w (2*L), φ z ∉ Y) :
    charge S X B Y ≤ C*p^α := by
  have h : Shoulder.Cut f {z | z.im < f z.re} :=
    ⟨measurableSet_lt Complex.measurable_im (hm.comp Complex.measurable_re),
      fun _ h => h,fun _ h => le_of_lt h⟩
  rw [rotated hφ hx hb hy]
  refine le_trans ?_ (hl hp frame h ⟨hφ.bounded hx,hwin⟩)
  exact Shoulder.local_charge hs he (Shoulder.window_box ..) (hφ.bounded hx) h.measurable
    (hφ.bounded hb) (hφ.bounded hy) (hbx.preimage φ) (hxy.preimage φ)
    (disjoint_left.mpr hfar) (fun z hz _ => (hcut z hz).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact
end
