module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Interior.Support
public import NonzeroQFT.HankelPacket
import NonzeroQFT.HankelMirrorVolume

/-! Translation transports a concentrating probe to the translated
point. Strict domination on the compact supports of the two anchor
windows persists under all sufficiently small translations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Local

open Critical Collision Filter QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (shiftProbe integral_shiftProbe)
open scoped Topology

def shift (a : Point 2) (B : Source) : Source := fun i => shiftProbe a (B i)

theorem shift_apply (a : Point 2) (B : Source) (i : Fin 2) (x : Point 2) :
    shift a B i x = B i (x - a) := rfl

theorem shift_support (a : Point 2) (f : RealTest) :
    tsupport ⇑(shiftProbe a f) ⊆ (fun x => x - a) ⁻¹' tsupport ⇑f :=
  tsupport_comp_subset_preimage ⇑f (continuous_id.sub continuous_const)

theorem shift_concentrates (a : Point 2) {f : ℕ → RealTest} {x : Point 2}
    (hf : Concentrates f x) : Concentrates (fun n => shiftProbe a (f n)) (x + a) := by
  refine ⟨fun n => ⟨(hf.1 n).1.comp_homeomorph (Homeomorph.subRight a),
    fun _ => (hf.1 n).2.1 _, (integral_shiftProbe _ _).trans (hf.1 n).2.2⟩, ?_⟩
  intro ε hε
  filter_upwards [hf.2 ε hε] with n hn y hy
  rw [add_comm x a, ← sub_sub]
  exact hn (y-a) (shift_support a (f n) hy)

variable {D : Set (Point 2)} {A B : Source}

theorem shift_supported (ho : IsOpen D) (hb : SupportedIn D B) :
    ∀ᶠ a : Point 2 in 𝓝 0, SupportedIn D (shift a B) := by
  unfold SupportedIn
  refine eventually_all.mpr fun i => ?_
  have hs : ∀ᶠ a : Point 2 in 𝓝 0, ∀ y ∈ tsupport ⇑(B i), y + a ∈ D := by
    refine (hb i).2.1.isCompact.eventually_forall_of_forall_eventually fun y hy => ?_
    exact ((continuous_snd.add continuous_fst).tendsto _).eventually
      (ho.mem_nhds (by simpa using (hb i).2.2 hy))
  filter_upwards [hs] with a ha
  refine ⟨fun _ => (hb i).1 _, (hb i).2.1.comp_homeomorph (Homeomorph.subRight a), ?_⟩
  intro x hx
  simpa only [sub_add_cancel] using ha (x-a) (shift_support a (B i) hx)

theorem shift_increment (ho : IsOpen D) (ha : SupportedIn D A) (hb : SupportedIn D B)
    (hpos : ∀ i, ∀ x ∈ tsupport ⇑(A i), A i x < B i x) :
    ∀ᶠ a : Point 2 in 𝓝 0, SupportedIn D (shift a B - A) := by
  have hs : ∀ᶠ a : Point 2 in 𝓝 0,
      ∀ i, ∀ x ∈ tsupport ⇑(A i), A i x < shift a B i x := by
    refine eventually_all.mpr fun i => ?_
    refine (ha i).2.1.isCompact.eventually_forall_of_forall_eventually fun x hx => ?_
    have ht : Continuous (fun p : Point 2 × Point 2 => B i (p.2 - p.1) - A i p.2) :=
      ((B i).continuous.comp (continuous_snd.sub continuous_fst)).sub
        ((A i).continuous.comp continuous_snd)
    have h₀ : 0 < B i (x - 0) - A i x := by rw [sub_zero]; exact sub_pos.mpr (hpos i x hx)
    filter_upwards [(ht.tendsto (0,x)).eventually_const_lt h₀]
      with p hp
    exact sub_pos.mp hp
  filter_upwards [shift_supported ho hb, hs] with a hu hle
  refine hu.sub_of_le ha fun i x => ?_
  by_cases hx : x ∈ tsupport ⇑(A i)
  · exact (hle i x hx).le
  rw [image_eq_zero_of_notMem_tsupport hx]
  exact (hu i).1 x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Local
end
