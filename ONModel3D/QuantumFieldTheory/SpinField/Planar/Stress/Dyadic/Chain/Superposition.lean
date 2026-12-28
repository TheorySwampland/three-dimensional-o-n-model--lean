module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Polynomial

/-!
# Superposition of rigid jets

The site derivatives act on the sensor table only. All velocity and
flux labels are held fixed when applying a chain.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain

open QFTInfra.Foundation Matrix

theorem velocity_add (X Y : Motion) (z : Point 2) :
    velocity (X + Y) z = velocity X z + velocity Y z := by
  simp only [velocity, Prod.fst_add, Prod.snd_add, map_add]
  abel

theorem flux_add (X Y : Motion) (x y z : Point 2) :
    rigidFlux (X + Y) x y z = rigidFlux X x y z + rigidFlux Y x y z := by
  simp only [rigidFlux, velocity_add, add_dotProduct, add_div]

theorem first_add (z : Point 2) (X Y : Motion) (p q : Probe) :
    first z (X + Y) p q = first z X p q + first z Y p q := by
  simp only [first, Prod.snd_add, velocity_add, add_dotProduct, map_add, LinearMap.add_apply,
    dotProduct_add]
  ring

theorem polar_add (u b c p : Point 2) :
    polar u (b + c) p = polar u b p + polar u c p := by
  simp only [polar, dotProduct_add, add_dotProduct, smul_add]
  funext i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem second_add (x y : Point 2) (X Y : Motion) (p q r : Probe) :
    second x y (X + Y) p q r = second x y X p q r + second x y Y p q r := by
  simp only [second, Prod.snd_add, velocity_add, map_add, LinearMap.add_apply, angular,
    polar_add, axial, vertex, dotProduct_add]
  ring

theorem centroidMotion_add (J K : Jet) (x y z : Point 2) :
    centroidMotion (J + K) x y z = centroidMotion J x y z + centroidMotion K x y z := by
  simp only [centroidMotion, Pi.add_apply, smul_add]
  abel

theorem delta_add (J K : Jet) (x y z : Point 2) :
    delta (J + K) x y z = delta J x y z + delta K x y z := by
  simp only [delta, Pi.add_apply, smul_add, smul_sub]
  abel

theorem two_add (J K : Jet) (x y : Point 2) (p q : Probe) :
    two (J + K) x y p q = two J x y p q + two K x y p q := by
  have he : (J + K) y - (J + K) x = J y - J x + (K y - K x) := by
    simp only [Pi.add_apply]
    abel
  simp only [two, he, first_add]
  ring

theorem three_add (J K : Jet) (I H : Flux) (x y z : Point 2) (p q r : Probe) :
    three (J + K) (I + H) x y z p q r = three J I x y z p q r + three K H x y z p q r := by
  simp only [three, delta_add, second_add, centroidMotion_add, flux_add, Pi.add_apply]
  ring

theorem coefficient_zero {n : ℕ} (hn : n ≠ 2) (hm : n ≠ 3) (J : Jet) (I : Flux)
    (x : Fin n → Point 2) (b : Fin n → Label) : coefficient J I n x b = 0 := by
  unfold coefficient
  split <;> first | contradiction | rfl

theorem coefficient_add (J K : Jet) (I H : Flux) (n : ℕ)
    (x : Fin n → Point 2) (b : Fin n → Label) :
    coefficient (J + K) (I + H) n x b = coefficient J I n x b + coefficient K H n x b := by
  by_cases h₂ : n = 2
  · subst n
    exact two_add J K _ _ _ _
  by_cases h₃ : n = 3
  · subst n
    exact three_add J K I H _ _ _ _ _ _
  simp only [coefficient_zero h₂ h₃, zero_add]

@[simp] theorem first_zero (z : Point 2) (p q : Probe) : first z 0 p q = 0 := by
  simpa only [zero_add, left_eq_add] using first_add z 0 0 p q

@[simp] theorem second_zero (x y : Point 2) (p q r : Probe) : second x y 0 p q r = 0 := by
  simpa only [zero_add, left_eq_add] using second_add x y 0 0 p q r

theorem mean_const (X : Motion) (x y z : Point 2) :
    centroidMotion (fun _ => X) x y z = X := by
  simp only [centroidMotion, smul_add]
  module

theorem coefficient_rigid (X : Motion) (n : ℕ) (x : Fin n → Point 2) (b : Fin n → Label) :
    coefficient (fun _ => X) (rigidFlux X) n x b = 0 := by
  by_cases h₂ : n = 2
  · subst n
    simp [coefficient, two]
  by_cases h₃ : n = 3
  · subst n
    simp [coefficient, three, delta, mean_const]
  exact coefficient_zero h₂ h₃ _ _ _ _

theorem coefficient_sub (J K : Jet) (I H : Flux) (n : ℕ)
    (x : Fin n → Point 2) (b : Fin n → Label) :
    coefficient (J - K) (I - H) n x b = coefficient J I n x b - coefficient K H n x b := by
  apply eq_sub_iff_add_eq.mpr
  rw [← coefficient_add, sub_add_cancel, sub_add_cancel]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain
end
