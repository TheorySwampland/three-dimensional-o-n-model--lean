module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Atom
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Point.Packet

/-! Radial point splitting at an arbitrary center sufficiently close to
zero. At the center this is precisely the six-pair state of the shear
construction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion

open Critical QFTInfra.Foundation QFTInfra.CFT
open Filter Insertion.Radial
open scoped Topology ContDiff RealInnerProductSpace NNReal

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ B r : ℝ} {A : Tensor}

def splitAtom (Δ B : ℝ) (A : Tensor) (j : Insertion.Radial.Index) : Atom where
  n := 2
  l := ![color j, color j]
  y h := ![h • dir j, -(h • dir j)]
  c h := coefficient Δ B h A j

def splitPacket (G : ScalarStressKernel 2 (Fin 2)) (Δ B : ℝ) (A : Tensor) :
    ℝ → Point 2 → Space G Δ := packet G Δ (splitAtom Δ B A)

theorem splitAtom_valid (Δ B : ℝ) (A : Tensor) (j : Insertion.Radial.Index) :
    (splitAtom Δ B A j).Valid Δ 3 1 := by
  refine ⟨fun _ hr hr' => (face hr hr' j).good, ?_, ?_⟩
  · intro h t _ _ _
    funext i
    rw [Pi.smul_apply]
    change Fin 2 at i
    fin_cases i <;> simp [splitAtom, smul_neg, smul_smul]
  · intro h t hh _ ht
    simp only [splitAtom, coefficient, amplitude_mul Δ B ht.1 hh, energy_eq Δ 2 ht.1,
      Nat.cast_ofNat]
    rw [show 2 * Δ - 3 = -3 + 2 * Δ by ring, Real.rpow_add ht.1]
    ring

theorem splitPacket_zero (G : ScalarStressKernel 2 (Fin 2)) (Δ B : ℝ) (A : Tensor)
    (hr : 0 < r) (hr' : r < 1) :
    splitPacket G Δ B A r 0 = Shear.splitState G Δ B r A := by
  rw [Shear.splitState, dite_eq_left (And.intro hr hr'), splitPacket, packet, combine]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [move_zero, vector_eq_state]
  rfl

theorem splitPacket_tendsto {v : Space G Δ}
    (h : Tendsto (fun h => Shear.splitState G Δ B h A) (𝓝[>] 0) (𝓝 v)) :
    Tendsto (fun h => splitPacket G Δ B A h 0) (𝓝[>] 0) (𝓝 v) := by
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds zero_lt_one)] with r hr hr'
  exact (splitPacket_zero G Δ B A hr hr').symm

theorem splitPacket_family (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    {v : Space G Δ} (h : Tendsto (fun h => Shear.splitState G Δ B h A) (𝓝[>] 0) (𝓝 v)) :
    RadialFamily G Δ 3 1 (splitPacket G Δ B A) :=
  packet_family hc hb zero_lt_one (splitAtom_valid Δ B A) ⟨v,splitPacket_tendsto h⟩

theorem split_mode (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    {v : Space G Δ} (h : Tendsto (fun h => Shear.splitState G Δ B h A) (𝓝[>] 0) (𝓝 v)) :
    Mode G Δ 3 v := by
  simpa only [List.length_nil, Nat.cast_zero, add_zero] using
    (splitPacket_family hc hb h).jet_mode [] (splitPacket_tendsto h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion
end
