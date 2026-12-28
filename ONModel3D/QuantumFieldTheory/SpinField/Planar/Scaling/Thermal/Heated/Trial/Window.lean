module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Trial.Rows
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Trial.Diagonal

/-! A signed magnetic window on the physical realization. Its inputs
are a bound on finite-row placements and a replacement for one heat
insertion on separated configurations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Trial

open Critical Heat Quadrature Filter NonGaussian MeasureTheory Set
open QFTInfra.Foundation (Point)
open Reheat (profile)
open scoped Topology

variable {m N : ℕ} {K : Fin m → Set (Point 2)} {d : Kernel.Position}
    {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {u : ℕ → ℕ}
    {t : ℝ} {P Q : FieldLaw 2} {h : HeatedLimit ν S p (Unit.T ν) t u Q P}
    {D : Marking ν t u} {E : SingleBond} {κ s B L : ℝ}

def Window (h : HeatedLimit ν S p (Unit.T ν) t u Q P) (E : SingleBond)
    (d : Kernel.Position) (v : Point 2) (κ : ℝ) (N : ℕ) (s B L : ℝ) : Prop :=
  ∃ (m : ℕ) (K : Fin m → Set (Point 2)) (r : Fin m → Bool) (j : Fin 3)
    (w : Fin m → Point 2 → ℝ) (α q M A C : ℝ),
    Frame K d v ∧ (∀ i, Continuous (w i)) ∧ (∀ i x, x ∉ K i → w i x = 0) ∧
    0 < α ∧ 4*α < q ∧ q < 3 ∧ M+11 ≤ A*(q-4*α) ∧ 0 ≤ C ∧
    C * (∫ z, Diagonal.envelope q z ∂Diagonal.domain (Quadrature.double K)) ≤ B ∧
    Coarse (Quadrature.double K) α M s C (rows h d v j r w) ∧
    Packets (Quadrature.double K) P κ N α A s C (Quadrature.weight w)
      (fun z => sample E P d v (Fin.append r (reverse r)) (both z))
      (fun z => sample E P d v (Fin.append r r) (both z)) ∧
    L = Quadrature.read K w (sample E P d v r)

theorem Window.trial (a : Window h E d D.z κ N s B L)
    (he : Insertion h E) (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hT : Tendsto (Unit.T ν) atTop atTop) (ht : 0 ≤ t)
    (hz : Tendsto (fun i => rate betaChi (Unit.T ν) Thermal.m (u i) t) atTop (𝓝 0))
    (hg : Relative (profile P)) (hw : ∀ n, D.word n = outerWord (mesh h n) d)
    (hd : d.1 ≠ d.2) (hv : D.z ∈ Sensor.off d) (hs : 1 ≤ s) (hn : 1 ≤ N) :
    ∃ b ∈ localClass P κ N s, Nonempty (Heat.Trial D s B b L) := by
  obtain ⟨m,K,r,j,w,α,q,M,A,C,hf,hc,ho,hα,hq,hq',hM,hC,hB,hr,hp',rfl⟩ := a
  obtain ⟨b,hb,hh⟩ := Layer.select hν hS hp h hT ht hg hs κ hn
  have H := zero_lt_one.trans_le hs
  have hi (n : ℕ) (i : Fin m) : IntegrableOn (normalized (Layer.multiplier h) w n i) (K i) :=
    ContinuousOn.integrableOn_compact (hf.compact i) ((continuous_const.mul (hc i)).continuousOn)
  have h₁ := single he hν hS hp hT ht hz hg hw hd hv hf r j
  have h₂ := double he hν hS hp hT ht hz hg hw hd hv hf r j ho
  have hlim := fun z ha => rows_limit hw hf j r w z (fun hz' => h₂ z hz' ha)
  refine ⟨b,hb,⟨Quadrature.trial D j (tiles h hf.compact) r (normalized (Layer.multiplier h) w)
    (g := quadratic (sample E P d D.z) r w) hf.compact hi
    (fun n i x hx => by rw [normalized,ho i x hx,mul_zero])
    (line_limit hc h₁) ?_ ?_ ?_⟩⟩
  · rw [rows_eq hw]
    exact ⟨α,C * s ^ M,hα,by linarith,by positivity,hr⟩
  · rw [rows_eq hw]
    exact hlim
  · exact ⟨α,q,M,A,C,hα,hq,hq',hM,hC,hB,hp'.far hs hC hh,hr.near hlim A⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Trial
