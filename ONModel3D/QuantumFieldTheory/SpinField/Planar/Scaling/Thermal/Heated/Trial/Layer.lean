module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Trial.Tile

/-! A single moving lattice word suffices for all the magnetic
and heat entries of an angular layer. Extra legs and the sensor
are read in the same cells as the marking of the outer dipole. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Trial

open Critical Heat Quadrature Filter NonGaussian Set
open QFTInfra.Foundation (Point)
open Reheat (profile)
open scoped Topology

variable {m : ℕ} {K : Fin m → Set (Point 2)} {d : Kernel.Position}
    {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {u : ℕ → ℕ}
    {t : ℝ} {P Q : FieldLaw 2} {h : HeatedLimit ν S p (Unit.T ν) t u Q P}
    {D : Marking ν t u} {E : SingleBond}

def sample (E : SingleBond) (P : FieldLaw 2) (d : Kernel.Position) (v : Point 2)
    (r : Fin m → Bool) (y : Position m) : Layer :=
  Insertion.table E P r (attach d y) v

variable (he : Insertion h E) (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hT : Tendsto (Unit.T ν) atTop atTop) (ht : 0 ≤ t)
    (hz : Tendsto (fun i => rate betaChi (Unit.T ν) Thermal.m (u i) t) atTop (𝓝 0))
    (hg : Relative (profile P)) (hw : ∀ n, D.word n = outerWord (mesh h n) d)

include he hν hS hp hT ht hz hg hw

theorem observed {I : Type} {l : Filter I} [l.IsCountablyGenerated] {k : I → ℕ}
    (hk : Tendsto k l atTop) {x : I → Position m} {y : Position m} (hx : Tendsto x l (𝓝 y))
    (hy : Function.Injective (attach d y)) (hv : ∀ i, D.z ≠ attach d y i)
    (r : Fin m → Bool) (j : Fin 3) :
    Layer.Limit (fun i => Quadrature.layer D j (Layer.multiplier h) (k i) m
      (Sign.charge r (Collision.cell (mesh h (k i)) ∘ x i))) l (sample E P d D.z r y) := by
  have hm := he.layer hν hS hp hT ht hz hg hk r hy hv (placement h hk hx d)
    (moving h hk tendsto_const_nhds) j
  simpa only [Quadrature.layer,hw,tail] using! hm

theorem single (hd : d.1 ≠ d.2) (hv : D.z ∈ Sensor.off d) (hf : Frame K d D.z)
    (r : Fin m → Bool) (j : Fin 3) (x : Position m) (hx : x ∈ support K) :
    Layer.Limit (fun y : ℕ × Position m =>
      singleLayer D j (tiles h hf.compact) r (Layer.multiplier h) y.1 y.2)
      (atTop ×ˢ 𝓝[support K] x) (sample E P d D.z r x) := by
  obtain ⟨hy,hp'⟩ := hf.single hd hv hx
  simp only [singleLayer,gridCharge]
  exact observed he hν hS hp hT ht hz hg hw tendsto_fst
    (tendsto_snd.mono_right nhdsWithin_le_nhds) hy hp' r j

theorem double (hd : d.1 ≠ d.2) (hv : D.z ∈ Sensor.off d) (hf : Frame K d D.z)
    (r : Fin m → Bool) (j : Fin 3) {w : Fin m → Point 2 → ℝ}
    (ho : ∀ i x, x ∉ K i → w i x = 0)
    (z : Diagonal.Positions (Fin m)) (hW : Quadrature.weight w z ≠ 0)
    (ha : ∀ i, 0 < Diagonal.gap z i) :
    Layer.Limit (fun n =>
      differenceLayer D j (tiles h hf.compact) r (Layer.multiplier h) n z) atTop
        (sample E P d D.z (Fin.append r (reverse r)) (both z)) ∧
    Layer.Limit (fun n =>
      sumLayer D j (tiles h hf.compact) r (Layer.multiplier h) n z) atTop
        (sample E P d D.z (Fin.append r r) (both z)) := by
  obtain ⟨hy,hp'⟩ := hf.double hd hv ho hW ha
  have hl (r' : Fin (m+m) → Bool) :=
    observed he hν hS hp hT ht hz hg hw (show Tendsto id (atTop : Filter ℕ) atTop from tendsto_id)
      tendsto_const_nhds hy hp' r' j
  constructor
  · simpa only [differenceLayer,gridCharge,difference,two_mul,id_eq] using hl (Fin.append r (reverse r))
  · simpa only [sumLayer,gridCharge,doubled,two_mul,id_eq] using hl (Fin.append r r)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Trial
