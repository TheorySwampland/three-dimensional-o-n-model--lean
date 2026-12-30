module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Contact.Schedule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Contact.Bounded
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A failure of the lower bound already gives a bounded secant.
Take a moving arm limit only on that filter, and apply the physical
comparison there. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Contact

open Filter MeasureTheory Set Real
open Equator.Loop.Time
open Equator.Window.Pulse
open UniqueCFT.Modular.Inclusion
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Pulse
open scoped Topology

def Moving (b : ℕ → Length.Band) (t : ℕ → ℝ) (U : Ultrafilter ℕ) (K : ℝ) : Prop :=
  ∀ᵐ s : ℝ, ∀ x : ℕ → ℝ, Tendsto x U (𝓝 s) → ∀ v ∈ Ioc (0:ℝ) 1, ∀ᶠ i in U,
    -gap (b i) v (t i+x i) ≤ K * v ^ (1/8:ℝ)

variable {b : ℕ → Length.Band} {Z C d : ℝ}

universe w

theorem moving (a : Rectangle.Strips b C d) (hZ : 0 ≤ Z) :
    ∃ K ≥ (0:ℝ), ∀ {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {G : Ground H} {t : ℕ → ℝ}
      {U : Ultrafilter ℕ} {V : Filter Light.Index} [V.NeBot],
      Source G → (∀ s, Lower.ProbePrice (Lower.Scale.ground G s) Z) →
        Price b t U → (U : Filter ℕ) ≤ atTop → Tendsto t U atTop → V ≤ Light.mesh U →
        Pairs b G.vacuum (planeNet G.net) t V → Enlargement b G.vacuum (planeNet G.net) t V →
        Moving b t U K := by
  obtain ⟨L,hL,hl⟩ := a.bound
  obtain ⟨D,hD,hd⟩ := Lower.dyadic (by norm_num : (0:ℝ) < 1/128)
  let A := max L (cost Z)
  have hA : 0 ≤ A := hL.trans (le_max_left ..)
  refine ⟨D*A+1,by positivity,?_⟩
  intro H _ _ _ _ G t U V _ q hq hprice hU ht hV hp he
  have h := bounded_contact hprice hU hV q.unit q.planar hp he
  filter_upwards [h,Lower.Scale.radii q.outer] with s hs hg
  intro x hx v hv
  obtain ⟨z,_,hz⟩ := a.limit t U s
  have hz₀ : z ≤ A := le_of_tendsto (hz x hx)
    (.of_forall fun i => (hl i _).2.trans (le_max_left ..))
  have hz' := Rectangle.lower a hprice ht hV q.unit q.planar hp he hz
  by_contra hbad
  have hbad' := Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp hbad)
  have hsec : ∀ᶠ i in U, Tube.arm (entropy (b i)) v (t i+x i) / v ≤ L := by
    filter_upwards [hbad'] with i hi
    have hpos := mul_nonneg (by positivity : 0 ≤ D*A+1) (rpow_nonneg hv.1.le (1/8:ℝ))
    unfold gap at hi
    linarith only [hi,hpos,(hl i (t i+x i)).2]
  obtain ⟨e,he'⟩ := arm_limit hv.1 hsec
  have hr := recursion q hZ (hq s) hs hz' hg hx he'
  have hle := hd (q := fun u => e u / u) hA hz₀ he'.order.nonneg he'.order.secant
    (fun n hn => (hr n hn).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (le_max_right L (cost Z)) (rpow_nonneg (by positivity) _)))) v hv
  have hlt : z - e v / v < (D*A+1)*v^(1/8:ℝ) := by
    linarith only [hle,rpow_pos_of_pos hv.1 (1/8:ℝ)]
  have hlim := (hz x hx).sub ((he' hv.1 (fun _ => v) tendsto_const_nhds).div_const v)
  apply hbad
  filter_upwards [hlim.eventually_lt_const hlt] with i hi
  simpa only [gap,neg_sub] using hi.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Contact
end
