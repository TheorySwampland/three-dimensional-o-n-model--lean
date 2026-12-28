module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Window.Atom
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Packet.Transfer
import NonzeroQFT.AngularVolume

/-! Change variables in one of the two window blocks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Window

open Critical NonGaussian QFTInfra.Foundation MeasureTheory Filter
open Critical.Interaction hiding radius
open scoped Topology RealInnerProductSpace

open QFTInfra.CFT
open Scaling.Collision (HasProducts)

variable {μ : FieldLaw 2} {K : Kernel 2} {Δ : ℝ} {n m : ℕ}

open Multiple.Expansion.Window (Block)
open Shear.Positive (Magnetic)
open Insertion.Radial (state)
open Stress.Geometry

variable {a b : Block}

open UniqueCFT.Kelvin (positions differential)
open Multiple.Expansion.Window (kelvin kelvin_acts)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (ae_injective_config)

theorem kelvin_factor (Δ : ℝ) {x : Point 2} (hx : x ≠ 0) :
    ((radius x ^ 2)⁻¹ ^ 3) * radius (inversion x) ^ (2*Δ-6) = (radius x ^ (2*Δ))⁻¹ := by
  have hp := radius_pos hx
  have h₁ : (radius x ^ 2)⁻¹ ^ 3 = (radius x ^ (6:ℝ))⁻¹ := by
    rw [inv_pow, ← pow_mul]
    norm_num
  rw [h₁, Insertion.Radial.inv_radius hx, Real.inv_rpow hp.le, Real.rpow_sub hp, inv_div]
  field_simp

theorem invert_mass (Δ : ℝ) (ha : a.good) {x : Config 2 a.n} (hx : x ∈ Packet.Away a.n) :
    |(differential x).det| * mass (kelvin Δ ∘ a.f) (positions x) =
      (∏ i, radius (x i) ^ (2*Δ))⁻¹ * mass a.f x := by
  have hd : |(differential x).det| = ∏ i, (radius (x i) ^ 2)⁻¹ ^ 3 :=
    UniqueCFT.Kelvin.abs_det_positions hx
  rw [hd]
  change _ * (∏ i, kelvin Δ (a.f i) (positions x i)) = _ * (∏ i, a.f i (x i))
  rw [← Finset.prod_mul_distrib, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  change (radius (x i) ^ 2)⁻¹ ^ 3 * kelvin Δ (a.f i) (UniqueCFT.Kelvin.inv (x i)) = _
  rw [kelvin_acts Δ _ (ha i), UniqueCFT.Kelvin.inv_inv, ← mul_assoc]
  exact congrArg (· * a.f i (x i)) (kelvin_factor Δ (hx i))

theorem pull_point (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (ha : Interior a) (hb : Interior b) {x : Config 2 a.n} {y : Config 2 b.n}
    (hx : x ∈ Packet.Away a.n) (hi : Function.Injective x) (hj : Function.Injective y) :
    Packet.gram (packet K Δ a) (packet K Δ b) (x,y) =
      |(differential x).det| * density K a.l (kelvin Δ ∘ a.f) b.l b.f (positions x,y) := by
  have he := invert_mass Δ ha.1 hx
  simp only [Packet.gram, packet, real_inner_smul_left, real_inner_smul_right, density]
  by_cases hx' : mass a.f x = 0
  · rw [hx'] at he
    rw [hx', zero_mul]
    calc
      _ = (|(differential x).det| * mass (kelvin Δ ∘ a.f) (positions x)) *
          (K (a.n+b.n) (Fin.append a.l b.l) (Fin.append (positions x) y) * mass b.f y) := by
            rw [he]
            ring
      _ = _ := by ring
  by_cases hy' : mass b.f y = 0
  · simp [hy']
  rw [Insertion.Radial.inner_state hc a.l (ha.good hi hx') b.l (hb.good hj hy'),
    Insertion.Radial.pairing, Insertion.Radial.spin, magneticExtension_spin]
  change mass b.f y * (mass a.f x * ((∏ i, radius (x i) ^ (2*Δ))⁻¹ *
    K (a.n+b.n) (Fin.append a.l b.l) (Fin.append (positions x) y))) = _
  rw [show |(differential x).det| *
      (K (a.n+b.n) (Fin.append a.l b.l) (Fin.append (positions x) y) *
        (mass (kelvin Δ ∘ a.f) (positions x) * mass b.f y)) =
      (|(differential x).det| * mass (kelvin Δ ∘ a.f) (positions x)) *
      (K (a.n+b.n) (Fin.append a.l b.l) (Fin.append (positions x) y) * mass b.f y) by ring, he]
  ring

theorem packet_gram (hm : HasProducts μ) (h : RepresentsCompactMoments μ K)
    (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (ha : Interior a) (hb : Interior b) :
    Integrable (Packet.gram (packet K Δ a) (packet K Δ b)) ∧
    (∫ p, Packet.gram (packet K Δ a) (packet K Δ b) p) =
      ⟪raw hm (a.invert Δ), raw hm b⟫ := by
  obtain ⟨hi,he⟩ := moment hm h a.l (ha.1.invert Δ).compact b.l hb.1.compact
  have hg : AEStronglyMeasurable (Packet.gram (packet K Δ a) (packet K Δ b))
      (volume.prod volume) := ((packet_measurable hc a).aestronglyMeasurable.comp_fst).inner
        (packet_measurable hc b).aestronglyMeasurable.comp_snd
  have hh : ∀ᵐ y : Config 2 b.n, Packet.Pull
      (fun x => density K a.l (kelvin Δ ∘ a.f) b.l b.f (x,y))
      (fun x => Packet.gram (packet K Δ a) (packet K Δ b) (x,y)) := by
    filter_upwards [ae_injective_config b.n] with y hy
    unfold Packet.Pull
    filter_upwards [Packet.ae_away a.n, ae_injective_config a.n] with x hx hx'
    exact pull_point hc ha hb hx hx' hy
  obtain ⟨hg',he'⟩ := Packet.transfer hi hg hh
  exact ⟨hg', he'.trans he⟩

theorem radial_inner (hm : HasProducts μ) (h : RepresentsCompactMoments μ K)
    (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (ha : Interior a) (hb : Interior b) :
    ⟪radial K Δ a, radial K Δ b⟫ = ⟪raw hm (a.invert Δ), raw hm b⟫ := by
  obtain ⟨hi, he⟩ := packet_gram hm h hc ha hb
  exact (Packet.inner_value (packet_measurable hc a) (packet_measurable hc b)
    (packet_gram hm h hc ha ha).1 (packet_gram hm h hc hb hb).1 hi).trans he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Window
end
