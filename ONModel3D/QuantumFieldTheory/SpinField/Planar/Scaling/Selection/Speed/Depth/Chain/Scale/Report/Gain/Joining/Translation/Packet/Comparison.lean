module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Together
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Charts

/-! Fix one count and price before ranging over sparse programs of marked sites and arbitrary translations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet

open Reference Finset
open Acceleration.Register
open Vacuum (blocks cover)
open scoped Classical Topology


variable {m : ℕ} {H r u δ : ℝ} {S P D T₀ : Finset (Finset Site)}
    {C : Finset (Finset (Finset Site))} {Y : Finset Site}

open Vacuum (available distant)
variable {M : Finset Site}

open Shield.Frontier.Letter (Mesh Register)
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Precision.Count (Connected)
open Real (exp)

open Vacuum (hits edges)
open Shield.Frontier.Letter (Attached)
variable {j k p : ℕ} {V : Finset (Finset Site)} {X : Finset Site}

open Vacuum (pieces)
variable {ℓ n : ℕ} {U U' : ℕ → Finset Site}


variable {A : Type} [MeasurableSpace A] [Fintype A] [Nonempty A]
    {Z : Tilt A} {t : ℂ} {B c v : ℝ} {R : Register Site} {x : Tower Z t H m n ℓ c}

variable {w : Payments} {F : Record}

open Metric
open Reflect.Readout (Reads)
open Attach (Launch starts)
variable {f : Test A} {W : Finset Site} {s : ℝ}

open Filter
variable {N N' e h : ℕ} {Z' : Tilt A} {T : ℕ → Tilt A}
    {d : Run m H N ℓ Z M f s B c} {d' : Run m H N' ℓ Z' M f s B c}

def Comparison (m : ℕ) (H : ℝ) (T : ℕ → Tilt A) (s : ℝ) : Prop :=
  ∀ p k : ℕ, ∃ (B c : ℝ) (e h : ℕ), 1 ≤ B ∧ 0 < c ∧ c ≤ Real.log 2/4 ∧
    options m H (p+k) k ≤ h ∧ ∀ᶠ ℓ : ℕ in atTop, ∀ n, 8*n ≤ ℓ → ∀ i ≥ ℓ,
    ∀ M ⊆ Translation.window n, M.card ≤ p → ∀ f : Test A, Reads M f →
      ∃ (d : Run m H ℓ ℓ (T ℓ) M f s B c) (d' : Run m H i ℓ (T i) M f s B c),
        Together d d' k e h

theorem Comparison.charts [MeasurableSingletonClass A] (hc : Comparison m H T s)
    (g : Geometry m H r u δ) (hs : 0 < s) : Attach.Charts T s := by
  intro p k
  obtain ⟨B,c,e,h,hB,hc,hc',hh,he⟩ := hc p k
  refine ⟨B,c,capacity H,e+k,h,hB,hc,hc',?_⟩
  filter_upwards [he,interior_room g k] with ℓ hℓ hr n hn i hi M hv hp a _ f hf
  obtain ⟨d,d',hd⟩ := hℓ n hn i hi M hv hp f hf
  exact ⟨_,_,hd.paired g (zero_le_one.trans hB) hs hv hp hh (hr n hn) a⟩

theorem Comparison.nonzero [MeasurableSingletonClass A] (hc : Comparison m H T s) :
    ∀ᶠ ℓ : ℕ in atTop, ∀ t ∈ ball (0:ℂ) s, (T ℓ).partition t ≠ 0 := by
  obtain ⟨_,_,_,_,_,_,_,_,he⟩ := hc 0 0
  filter_upwards [he] with ℓ hℓ t ht
  have hf : Reads ∅ (fun _ : Site → A => (0:ℝ)) :=
    ⟨fun _ _ _ => rfl,fun _ => le_rfl,fun _ => zero_le_one⟩
  obtain ⟨d,_,_⟩ := hℓ 0 (by omega) ℓ le_rfl ∅ (empty_subset _) le_rfl _ hf
  exact (d.tower t ht).nonzero

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet
end
